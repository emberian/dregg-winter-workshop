import PanZk.Passkey.Relation

/-! # The clientDataJSON automaton

`cdjDfa` is a deterministic automaton over bytes that the prover runs on the secret
clientDataJSON, padded with `0x00` bytes to the trace length. It is one automaton for every
statement: the challenge and the origin are checked separately, by the comparisons of
`limitedVerify` against public words. `cdjDfa_sound` (in `PanZk.Passkey.ClientDataDfa`) proves
that the two checks together give `clientDataOk`, for a clientDataJSON whose last byte is not
`0x00` and an origin of code points.

**The language.** A word is accepted when it is

    {"type":"webauthn.get","challenge":"B","origin":"S,"crossOrigin":false T 0x00*

where `B` is a run of base64url characters (`A-Z a-z 0-9 - _`), `S` is the rest of a JSON string
(the body after the opening quote, through the closing quote: UTF-8 checked as RFC 3629, escapes
as RFC 8259), and `T` is what may follow the fourth member of a JSON object as `Json.parse` reads
it: whitespace, then `}` or `,` and further members, then `}` and whitespace. The members in `T`
are read at the top level with these rules:

* a key must not be `type`, `challenge`, `origin`, `crossOrigin` or `topOrigin`. Keys are matched
  on their raw bytes; a backslash while the raw bytes still spell a prefix of one of those names
  (the empty prefix included) is rejected, since an escape there could spell the name;
* a value is a string, a number, `true`, `false`, `null`, or an object or array whose members or
  elements are strings, numbers or literals (nesting depth at most one below the top level).

**Restrictions against the relation** (texts `clientDataOk` accepts and this automaton does not;
each is a loss of completeness, not of soundness):

1. no whitespace inside the first four members, and the type and challenge values without
   escapes. `limitedVerify` already fixes these bytes, so for a text that passes it this is no
   restriction at all;
2. a member after the fourth whose value nests deeper than one level (`{"a":{"b":{}}}` or
   `[[1]]` as a member value);
3. a member after the fourth whose key starts with an escape, or has one while its raw bytes are
   still a prefix of a reserved name (`"\u0061"`, `"orig\u0069n"`, `"t\u0079"`); an escape
   anywhere after the raw bytes have left every reserved name (`"x\u0041"`) is accepted.

The states are a small inductive type `St`, numbered by `enc`. `stepS track` is the transition
function; `track = false` drops the reserved-key matching, which is the weakened automaton the
teeth below run against. -/

namespace PanZk.Passkey.ClientDataDfa

open Json (isWs isDigit isTail hexVal shortEscape)

set_option autoImplicit false

/-! ## The string lexer -/

/-- Where the lexer is inside a string: between characters (`normal`), after a backslash
(`esc`), with `k` hex digits of a `\u` escape still to read (`u4 … u1`), with `k` arbitrary UTF-8
tail bytes still to read (`t1 … t3`), or after a lead byte whose first tail byte has a narrowed
range (`e0`, `ed`, `f0`, `f4`; RFC 3629 §4). -/
inductive Lx
  | normal | esc | u4 | u3 | u2 | u1 | t1 | t2 | t3 | e0 | ed | f0 | f4
  deriving DecidableEq, Repr

inductive LexR
  | go (l : Lx)
  | close
  | fail
  deriving DecidableEq, Repr

/-- One byte of a string after its opening quote. The UTF-8 lead classes are those of
`Json.utf8Char`, in the same order. -/
def lexNormal (b : UInt8) : LexR :=
  if b == 0x22 then .close
  else if b == 0x5C then .go .esc
  else if b < 0x20 then .fail
  else if b < 0x80 then .go .normal
  else if 0xC2 ≤ b && b ≤ 0xDF then .go .t1
  else if b == 0xE0 then .go .e0
  else if (0xE1 ≤ b && b ≤ 0xEC) || b == 0xEE || b == 0xEF then .go .t2
  else if b == 0xED then .go .ed
  else if b == 0xF0 then .go .f0
  else if 0xF1 ≤ b && b ≤ 0xF3 then .go .t3
  else if b == 0xF4 then .go .f4
  else .fail

def lex : Lx → UInt8 → LexR
  | .normal, b => lexNormal b
  | .esc, b => if (shortEscape b).isSome then .go .normal else if b == 0x75 then .go .u4 else .fail
  | .u4, b => if (hexVal b).isSome then .go .u3 else .fail
  | .u3, b => if (hexVal b).isSome then .go .u2 else .fail
  | .u2, b => if (hexVal b).isSome then .go .u1 else .fail
  | .u1, b => if (hexVal b).isSome then .go .normal else .fail
  | .t1, b => if isTail b then .go .normal else .fail
  | .t2, b => if isTail b then .go .t1 else .fail
  | .t3, b => if isTail b then .go .t2 else .fail
  | .e0, b => if 0xA0 ≤ b && b ≤ 0xBF then .go .t1 else .fail
  | .ed, b => if 0x80 ≤ b && b ≤ 0x9F then .go .t1 else .fail
  | .f0, b => if 0x90 ≤ b && b ≤ 0xBF then .go .t2 else .fail
  | .f4, b => if 0x80 ≤ b && b ≤ 0x8F then .go .t2 else .fail

/-! ## States -/

/-- Where a value sits: a member of the top-level object, a member of an object nested in one,
or an element of an array nested in one. -/
inductive VC
  | tl | obj | arr
  deriving DecidableEq, Repr

/-- Which string is being lexed. -/
inductive SC
  | origin | tlKey | nKey | val (v : VC)
  deriving DecidableEq, Repr

/-- Inside a number: after `-`, after an integer part `0`, in an integer part `1-9 *DIGIT`,
after `.`, in a fraction, after `e`/`E`, after an exponent sign, in an exponent. -/
inductive Nm
  | minus | zero | int | dot | frac | e | esign | exp
  deriving DecidableEq, Repr

/-- Inside `true`, `false` or `null`, after its first `k` letters. -/
inductive Lt
  | t1 | t2 | t3 | f1 | f2 | f3 | f4 | n1 | n2 | n3
  deriving DecidableEq, Repr

inductive St
  /-- `i` bytes into the fixed bytes of the first four members (`segBytes`). -/
  | seg (i : Fin 67)
  /-- inside the challenge string -/
  | chal
  | str (c : SC) (l : Lx)
  | num (v : VC) (n : Nm)
  | lit (v : VC) (l : Lt)
  /-- inside a top-level key whose raw bytes so far are the `i`-th of `trieNodes` -/
  | trie (i : Fin 38)
  /-- after a value: whitespace, then `,` or the closing bracket -/
  | after (v : VC)
  /-- where a value is expected, whitespace first -/
  | valExp (v : VC)
  /-- top level: after `,` (a key is expected), and after a key (`:` is expected) -/
  | keyExp | colon
  /-- nested object: after `{`, after a key, after `,` -/
  | objOpen | objColon | objKeyExp
  /-- nested array: after `[` -/
  | arrOpen
  /-- after the closing `}` of the text, and in the padding -/
  | done | pad
  | dead
  deriving DecidableEq, Repr

/-- The bytes the automaton fixes: the first four members up to the opening quote of the
challenge, from its closing quote to the opening quote of the origin, and from the closing quote
of the origin to the end of `false`. -/
def segBytes : List UInt8 :=
  ascii "{\"type\":\"webauthn.get\",\"challenge\":\"" ++ ascii ",\"origin\":\"" ++
    ascii ",\"crossOrigin\":false"

/-- The top-level keys that occur in the first four members or must be absent. -/
def reservedKeys : List (List UInt8) :=
  ["type", "challenge", "origin", "crossOrigin", "topOrigin"].map ascii

/-- Every prefix of a reserved key, each once; the empty prefix is the 0th. -/
def trieNodes : List (List UInt8) :=
  ["", "t", "ty", "typ", "type", "to", "top", "topO", "topOr", "topOri", "topOrig", "topOrigi",
    "topOrigin", "c", "ch", "cha", "chal", "chall", "challe", "challen", "challeng", "challenge",
    "cr", "cro", "cros", "cross", "crossO", "crossOr", "crossOri", "crossOrig", "crossOrigi",
    "crossOrigin", "o", "or", "ori", "orig", "origi", "origin"].map ascii

def trieIdx (q : List UInt8) : Option (Fin 38) :=
  match trieNodes.findIdx? (· == q) with
  | some j => if h : j < 38 then some ⟨j, h⟩ else none
  | none => none

/-- `A-Z a-z 0-9 - _`, RFC 4648 Table 2. -/
def isB64 (b : UInt8) : Bool :=
  (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A) || (0x30 ≤ b && b ≤ 0x39) || b == 0x2D ||
    b == 0x5F

/-! ## Transitions -/

def afterStr : SC → St
  | .origin => .seg ⟨47, by decide⟩
  | .tlKey => .colon
  | .nKey => .objColon
  | .val v => .after v

def strStep (c : SC) (l : Lx) (b : UInt8) : St :=
  match lex l b with
  | .go l' => .str c l'
  | .close => afterStr c
  | .fail => .dead

def afterStep (v : VC) (b : UInt8) : St :=
  if isWs b then .after v
  else match v with
    | .tl => if b == 0x2C then .keyExp else if b == 0x7D then .done else .dead
    | .obj => if b == 0x2C then .objKeyExp else if b == 0x7D then .after .tl else .dead
    | .arr => if b == 0x2C then .valExp .arr else if b == 0x5D then .after .tl else .dead

/-- The first byte of a value. Objects and arrays open only at the top level. -/
def valStart (v : VC) (b : UInt8) : St :=
  if b == 0x22 then .str (.val v) .normal
  else if b == 0x7B then (if v = .tl then .objOpen else .dead)
  else if b == 0x5B then (if v = .tl then .arrOpen else .dead)
  else if b == 0x74 then .lit v .t1
  else if b == 0x66 then .lit v .f1
  else if b == 0x6E then .lit v .n1
  else if b == 0x2D then .num v .minus
  else if b == 0x30 then .num v .zero
  else if isDigit b then .num v .int
  else .dead

def isExpMark (b : UInt8) : Bool := b == 0x65 || b == 0x45

/-- A byte that ends a number is read by the state after the value. -/
def numStep (v : VC) : Nm → UInt8 → St
  | .minus, b => if b == 0x30 then .num v .zero else if isDigit b then .num v .int else .dead
  | .zero, b =>
    if b == 0x2E then .num v .dot else if isExpMark b then .num v .e else afterStep v b
  | .int, b =>
    if isDigit b then .num v .int else if b == 0x2E then .num v .dot
    else if isExpMark b then .num v .e else afterStep v b
  | .dot, b => if isDigit b then .num v .frac else .dead
  | .frac, b =>
    if isDigit b then .num v .frac else if isExpMark b then .num v .e else afterStep v b
  | .e, b =>
    if b == 0x2B || b == 0x2D then .num v .esign else if isDigit b then .num v .exp else .dead
  | .esign, b => if isDigit b then .num v .exp else .dead
  | .exp, b => if isDigit b then .num v .exp else afterStep v b

def litStep (v : VC) : Lt → UInt8 → St
  | .t1, b => if b == 0x72 then .lit v .t2 else .dead
  | .t2, b => if b == 0x75 then .lit v .t3 else .dead
  | .t3, b => if b == 0x65 then .after v else .dead
  | .f1, b => if b == 0x61 then .lit v .f2 else .dead
  | .f2, b => if b == 0x6C then .lit v .f3 else .dead
  | .f3, b => if b == 0x73 then .lit v .f4 else .dead
  | .f4, b => if b == 0x65 then .after v else .dead
  | .n1, b => if b == 0x75 then .lit v .n2 else .dead
  | .n2, b => if b == 0x6C then .lit v .n3 else .dead
  | .n3, b => if b == 0x6C then .after v else .dead

/-- A top-level key: follow the raw bytes through the prefixes of the reserved keys; a closing
quote on a reserved key, or a backslash, is rejected; a byte that leaves every prefix hands the
key to the string lexer. -/
def trieStep (i : Fin 38) (b : UInt8) : St :=
  let p := trieNodes.getD i.val []
  if b == 0x22 then (if p ∈ reservedKeys then .dead else .colon)
  else if b == 0x5C then .dead
  else match trieIdx (p ++ [b]) with
    | some j => .trie j
    | none => strStep .tlKey .normal b

def segStep (i : Fin 67) (b : UInt8) : St :=
  if b == segBytes.getD i.val 0 then
    if i.val = 35 then .chal
    else if i.val = 46 then .str .origin .normal
    else if i.val = 66 then .after .tl
    else if h : i.val + 1 < 67 then .seg ⟨i.val + 1, h⟩ else .dead
  else .dead

def stepS (track : Bool) : St → UInt8 → St
  | .seg i, b => segStep i b
  | .chal, b => if isB64 b then .chal else if b == 0x22 then .seg ⟨36, by decide⟩ else .dead
  | .str c l, b => strStep c l b
  | .num v n, b => numStep v n b
  | .lit v l, b => litStep v l b
  | .trie i, b => trieStep i b
  | .after v, b => afterStep v b
  | .valExp v, b => if isWs b then .valExp v else valStart v b
  | .keyExp, b =>
    if isWs b then .keyExp
    else if b == 0x22 then (if track then .trie ⟨0, by decide⟩ else .str .tlKey .normal)
    else .dead
  | .colon, b => if isWs b then .colon else if b == 0x3A then .valExp .tl else .dead
  | .objOpen, b =>
    if isWs b then .objOpen else if b == 0x7D then .after .tl
    else if b == 0x22 then .str .nKey .normal else .dead
  | .objColon, b => if isWs b then .objColon else if b == 0x3A then .valExp .obj else .dead
  | .objKeyExp, b =>
    if isWs b then .objKeyExp else if b == 0x22 then .str .nKey .normal else .dead
  | .arrOpen, b => if isWs b then .arrOpen else if b == 0x5D then .after .tl else valStart .arr b
  | .done, b => if isWs b then .done else if b == 0 then .pad else .dead
  | .pad, b => if b == 0 then .pad else .dead
  | .dead, _ => .dead

def runS (track : Bool) (s : St) (bs : List UInt8) : St := bs.foldl (stepS track) s

/-! ## Numbering -/

def Lx.idx : Lx → Nat
  | .normal => 0 | .esc => 1 | .u4 => 2 | .u3 => 3 | .u2 => 4 | .u1 => 5 | .t1 => 6 | .t2 => 7
  | .t3 => 8 | .e0 => 9 | .ed => 10 | .f0 => 11 | .f4 => 12

def Lx.ofIdx : Nat → Lx
  | 0 => .normal | 1 => .esc | 2 => .u4 | 3 => .u3 | 4 => .u2 | 5 => .u1 | 6 => .t1 | 7 => .t2
  | 8 => .t3 | 9 => .e0 | 10 => .ed | 11 => .f0 | _ => .f4

def VC.idx : VC → Nat
  | .tl => 0 | .obj => 1 | .arr => 2

def VC.ofIdx : Nat → VC
  | 0 => .tl | 1 => .obj | _ => .arr

def SC.idx : SC → Nat
  | .origin => 0 | .tlKey => 1 | .nKey => 2 | .val v => 3 + v.idx

def SC.ofIdx : Nat → SC
  | 0 => .origin | 1 => .tlKey | 2 => .nKey | n => .val (VC.ofIdx (n - 3))

def Nm.idx : Nm → Nat
  | .minus => 0 | .zero => 1 | .int => 2 | .dot => 3 | .frac => 4 | .e => 5 | .esign => 6
  | .exp => 7

def Nm.ofIdx : Nat → Nm
  | 0 => .minus | 1 => .zero | 2 => .int | 3 => .dot | 4 => .frac | 5 => .e | 6 => .esign
  | _ => .exp

def Lt.idx : Lt → Nat
  | .t1 => 0 | .t2 => 1 | .t3 => 2 | .f1 => 3 | .f2 => 4 | .f3 => 5 | .f4 => 6 | .n1 => 7
  | .n2 => 8 | .n3 => 9

def Lt.ofIdx : Nat → Lt
  | 0 => .t1 | 1 => .t2 | 2 => .t3 | 3 => .f1 | 4 => .f2 | 5 => .f3 | 6 => .f4 | 7 => .n1
  | 8 => .n2 | _ => .n3

/-- The number of states. -/
def numSt : Nat := 253

def enc : St → Nat
  | .seg i => i.val
  | .chal => 67
  | .str c l => 68 + 13 * c.idx + l.idx
  | .num v n => 146 + 8 * v.idx + n.idx
  | .lit v l => 170 + 10 * v.idx + l.idx
  | .trie i => 200 + i.val
  | .after v => 238 + v.idx
  | .valExp v => 241 + v.idx
  | .keyExp => 244
  | .colon => 245
  | .objOpen => 246
  | .objColon => 247
  | .objKeyExp => 248
  | .arrOpen => 249
  | .done => 250
  | .pad => 251
  | .dead => 252

def dec (q : Nat) : St :=
  if h : q < 67 then .seg ⟨q, h⟩
  else if q = 67 then .chal
  else if q < 146 then .str (SC.ofIdx ((q - 68) / 13)) (Lx.ofIdx ((q - 68) % 13))
  else if q < 170 then .num (VC.ofIdx ((q - 146) / 8)) (Nm.ofIdx ((q - 146) % 8))
  else if q < 200 then .lit (VC.ofIdx ((q - 170) / 10)) (Lt.ofIdx ((q - 170) % 10))
  else if h : q - 200 < 38 then .trie ⟨q - 200, h⟩
  else if q < 241 then .after (VC.ofIdx (q - 238))
  else if q < 244 then .valExp (VC.ofIdx (q - 241))
  else if q = 244 then .keyExp
  else if q = 245 then .colon
  else if q = 246 then .objOpen
  else if q = 247 then .objColon
  else if q = 248 then .objKeyExp
  else if q = 249 then .arrOpen
  else if q = 250 then .done
  else if q = 251 then .pad
  else .dead

theorem Lx.idx_lt (l : Lx) : l.idx < 13 := by cases l <;> decide
theorem VC.idx_lt (v : VC) : v.idx < 3 := by cases v <;> decide
theorem SC.idx_lt (c : SC) : c.idx < 6 := by
  cases c with
  | val v => have := VC.idx_lt v; simp only [SC.idx]; omega
  | _ => decide
theorem Nm.idx_lt (n : Nm) : n.idx < 8 := by cases n <;> decide
theorem Lt.idx_lt (l : Lt) : l.idx < 10 := by cases l <;> decide

theorem Lx.ofIdx_idx (l : Lx) : Lx.ofIdx l.idx = l := by cases l <;> rfl
theorem VC.ofIdx_idx (v : VC) : VC.ofIdx v.idx = v := by cases v <;> rfl
theorem SC.ofIdx_idx (c : SC) : SC.ofIdx c.idx = c := by
  cases c with
  | val v => cases v <;> rfl
  | _ => rfl
theorem Nm.ofIdx_idx (n : Nm) : Nm.ofIdx n.idx = n := by cases n <;> rfl
theorem Lt.ofIdx_idx (l : Lt) : Lt.ofIdx l.idx = l := by cases l <;> rfl

theorem enc_lt (s : St) : enc s < numSt := by
  cases s with
  | seg i => have := i.isLt; simp only [enc, numSt]; omega
  | str c l => have := SC.idx_lt c; have := Lx.idx_lt l; simp only [enc, numSt]; omega
  | num v n => have := VC.idx_lt v; have := Nm.idx_lt n; simp only [enc, numSt]; omega
  | lit v l => have := VC.idx_lt v; have := Lt.idx_lt l; simp only [enc, numSt]; omega
  | trie i => have := i.isLt; simp only [enc, numSt]; omega
  | after v => have := VC.idx_lt v; simp only [enc, numSt]; omega
  | valExp v => have := VC.idx_lt v; simp only [enc, numSt]; omega
  | _ => decide

theorem dec_enc (s : St) : dec (enc s) = s := by
  cases s with
  | seg i => simp [enc, dec, i.isLt]
  | chal => rfl
  | str c l =>
    have := Lx.idx_lt l; have := SC.idx_lt c
    have h1 : (68 + 13 * c.idx + l.idx - 68) / 13 = c.idx := by omega
    have h2 : (68 + 13 * c.idx + l.idx - 68) % 13 = l.idx := by omega
    show dec (68 + 13 * c.idx + l.idx) = _
    unfold dec
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), h1, h2, SC.ofIdx_idx,
      Lx.ofIdx_idx]
  | num v n =>
    have := Nm.idx_lt n; have := VC.idx_lt v
    have h1 : (146 + 8 * v.idx + n.idx - 146) / 8 = v.idx := by omega
    have h2 : (146 + 8 * v.idx + n.idx - 146) % 8 = n.idx := by omega
    show dec (146 + 8 * v.idx + n.idx) = _
    unfold dec
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), h1, h2,
      VC.ofIdx_idx, Nm.ofIdx_idx]
  | lit v l =>
    have := Lt.idx_lt l; have := VC.idx_lt v
    have h1 : (170 + 10 * v.idx + l.idx - 170) / 10 = v.idx := by omega
    have h2 : (170 + 10 * v.idx + l.idx - 170) % 10 = l.idx := by omega
    show dec (170 + 10 * v.idx + l.idx) = _
    unfold dec
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), h1, h2, VC.ofIdx_idx, Lt.ofIdx_idx]
  | trie i =>
    have := i.isLt
    show dec (200 + i.val) = _
    unfold dec
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg St.trie (Fin.ext (Nat.add_sub_cancel_left ..))
  | after v =>
    have := VC.idx_lt v
    show dec (238 + v.idx) = _
    unfold dec
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
    simp [VC.ofIdx_idx]
  | valExp v =>
    have := VC.idx_lt v
    show dec (241 + v.idx) = _
    unfold dec
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp [VC.ofIdx_idx]
  | _ => rfl


end PanZk.Passkey.ClientDataDfa
