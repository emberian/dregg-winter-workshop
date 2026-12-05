namespace PanZk.Pancake

inductive Sexp where
  | atom (value : String)
  | string (value : String)
  | list (items : List Sexp)
  deriving BEq, Repr

instance : Nonempty Sexp := ⟨.atom ""⟩

namespace Sexp

partial def skipSpace (input : List Char) : List Char :=
  match input with
  | [] => []
  | c :: cs =>
      if c == '\n' ∨ c == '\r' ∨ c == '\t' ∨ c == ' ' then
        skipSpace cs
      else if c == ';' then
        skipSpace (dropComment cs)
      else
        input
where
  dropComment : List Char → List Char
    | [] => []
    | '\n' :: cs => cs
    | _ :: cs => dropComment cs

def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseStringBody : List Char → List Char → Except String (Sexp × List Char)
  | [], _ => .error "unterminated string"
  | '"' :: cs, acc => .ok (.string (String.ofList acc.reverse), cs)
  | '\\' :: 'x' :: a :: b :: cs, acc =>
      match hexValue a, hexValue b with
      | some hi, some lo => parseStringBody cs (Char.ofNat (16 * hi + lo) :: acc)
      | _, _ => .error "invalid hexadecimal string escape"
  | '\\' :: _, _ => .error "only \\xHH string escapes are accepted"
  | c :: cs, acc =>
      if c.toNat < 0x20 ∨ c.toNat > 0x7e then
        .error "unescaped non-printable string byte"
      else
        parseStringBody cs (c :: acc)

def isAtomDelimiter (c : Char) : Bool :=
  c == '(' ∨ c == ')' ∨ c == '"' ∨ c == ' ' ∨ c == '\n' ∨ c == '\r' ∨ c == '\t'

def parseAtomBody : List Char → List Char → Except String (Sexp × List Char)
  | [], [] => .error "expected an atom"
  | [], acc => .ok (.atom (String.ofList acc.reverse), [])
  | c :: cs, acc =>
      if isAtomDelimiter c then
        if acc.isEmpty then .error "expected an atom"
        else .ok (.atom (String.ofList acc.reverse), c :: cs)
      else
        parseAtomBody cs (c :: acc)

partial def parseOne (input : List Char) : Except String (Sexp × List Char) :=
  match skipSpace input with
  | [] => .error "expected a form"
  | '(' :: cs => parseList cs []
  | ')' :: _ => .error "unexpected closing parenthesis"
  | '"' :: cs => parseStringBody cs []
  | cs => parseAtomBody cs []
where
  parseList : List Char → List Sexp → Except String (Sexp × List Char)
    | input, acc =>
        match skipSpace input with
        | [] => .error "unterminated list"
        | ')' :: cs => .ok (.list acc.reverse, cs)
        | cs => do
          let (x, rest) ← parseOne cs
          parseList rest (x :: acc)

partial def parseForms (input : List Char) (acc : List Sexp) : Except String (List Sexp) :=
  match skipSpace input with
  | [] => .ok acc.reverse
  | cs => do
    let (x, rest) ← parseOne cs
    parseForms rest (x :: acc)

def parse (text : String) : Except String (List Sexp) :=
  parseForms text.toList []

def hexDigit (n : Nat) : Char :=
  "0123456789ABCDEF".toList.getD n '0'

def quote (value : String) : String :=
  let body := value.toList.foldl (fun out c =>
    let n := c.toNat
    if n < 0x20 ∨ n > 0x7e ∨ c == '"' ∨ c == '\\' then
      out ++ "\\x" ++ String.ofList [hexDigit (n / 16), hexDigit (n % 16)]
    else
      out ++ String.singleton c) ""
  "\"" ++ body ++ "\""

partial def render : Sexp → String
  | .atom value => value
  | .string value => quote value
  | .list items => "(" ++ String.intercalate " " (items.map render) ++ ")"

def renderFile (forms : List Sexp) : String :=
  String.intercalate "" (forms.map (fun form => render form ++ "\n"))

end Sexp
end PanZk.Pancake
