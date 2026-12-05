import PanZk.Pancake.Sexp
import PanZk.Pancake.Syntax

namespace PanZk.Pancake

abbrev Decode (α : Type) := Except String α

def ctor (name : String) (args : List Sexp) : Sexp :=
  .list (.atom name :: args)

def nat (n : Nat) : Sexp := .atom (toString n)
def word (w : BitVec n) : Sexp := nat w.toNat
def str (s : String) : Sexp := .string s
def list (xs : List Sexp) : Sexp := .list xs

def option (f : α → Sexp) : Option α → Sexp
  | none => ctor "None" []
  | some x => ctor "Some" [f x]

def pair (x y : Sexp) : Sexp := .list [x, y]

def asList (s : Sexp) : Decode (List Sexp) :=
  match s with
  | .list xs => .ok xs
  | _ => .error s!"expected a list, got {Sexp.render s}"

def asAtom (s : Sexp) : Decode String :=
  match s with
  | .atom value => .ok value
  | _ => .error s!"expected an atom, got {Sexp.render s}"

def asString (s : Sexp) : Decode String :=
  match s with
  | .string value => .ok value
  | _ => .error s!"expected a string, got {Sexp.render s}"

def asCtor (s : Sexp) : Decode (String × List Sexp) :=
  match s with
  | .list (.atom name :: args) => .ok (name, args)
  | _ => .error s!"expected a constructor form, got {Sexp.render s}"

def decodeNat (s : Sexp) : Decode Nat := do
  let text ← asAtom s
  match text.toNat? with
  | none => .error s!"invalid natural number: {text}"
  | some n =>
      if toString n == text then .ok n
      else .error s!"non-canonical natural number: {text}"

def decodeBoundedNat (bound : Nat) (s : Sexp) : Decode Nat := do
  let n ← decodeNat s
  if n < bound then .ok n else .error s!"number {n} is outside the machine-word range"

def decodeWord (n : Nat) (s : Sexp) : Decode (BitVec n) := do
  let value ← decodeBoundedNat (2 ^ n) s
  .ok (BitVec.ofNat n value)

def decodeBool : Sexp → Decode Bool
  | .atom "0" => .ok false
  | .atom "1" => .ok true
  | _ => .error "expected boolean 0 or 1"

def encodeBool : Bool → Sexp
  | false => nat 0
  | true => nat 1

def decodeOption (f : Sexp → Decode α) (s : Sexp) : Decode (Option α) := do
  let (name, args) ← asCtor s
  match name, args with
  | "None", [] => .ok none
  | "Some", [x] => .ok (some (← f x))
  | _, _ => .error "expected (None) or (Some value)"

def decodePair (f : Sexp → Decode α) (g : Sexp → Decode β) (s : Sexp) : Decode (α × β) := do
  match ← asList s with
  | [x, y] => .ok (← f x, ← g y)
  | _ => .error "expected a two-element tuple"

def decodeTriple (f : Sexp → Decode α) (g : Sexp → Decode β) (h : Sexp → Decode γ)
    (s : Sexp) : Decode (α × β × γ) := do
  match ← asList s with
  | [x, y, z] => .ok (← f x, ← g y, ← h z)
  | _ => .error "expected a three-element tuple"

def encodeBinop : Binop → Sexp
  | .Add => ctor "Add" []
  | .Sub => ctor "Sub" []
  | .And => ctor "And" []
  | .Or => ctor "Or" []
  | .Xor => ctor "Xor" []

def decodeBinop (s : Sexp) : Decode Binop := do
  let (name, args) ← asCtor s
  match name, args with
  | "Add", [] => .ok .Add
  | "Sub", [] => .ok .Sub
  | "And", [] => .ok .And
  | "Or", [] => .ok .Or
  | "Xor", [] => .ok .Xor
  | _, _ => .error "unknown binary operator"

def encodeCmp : Cmp → Sexp
  | .Equal => ctor "Equal" []
  | .Lower => ctor "Lower" []
  | .Less => ctor "Less" []
  | .Test => ctor "Test" []
  | .NotEqual => ctor "NotEqual" []
  | .NotLower => ctor "NotLower" []
  | .NotLess => ctor "NotLess" []
  | .NotTest => ctor "NotTest" []

def decodeCmp (s : Sexp) : Decode Cmp := do
  let (name, args) ← asCtor s
  match name, args with
  | "Equal", [] => .ok .Equal
  | "Lower", [] => .ok .Lower
  | "Less", [] => .ok .Less
  | "Test", [] => .ok .Test
  | "NotEqual", [] => .ok .NotEqual
  | "NotLower", [] => .ok .NotLower
  | "NotLess", [] => .ok .NotLess
  | "NotTest", [] => .ok .NotTest
  | _, _ => .error "unknown comparison operator"

def encodeShift : Shift → Sexp
  | .Lsl => ctor "Lsl" []
  | .Lsr => ctor "Lsr" []
  | .Asr => ctor "Asr" []
  | .Ror => ctor "Ror" []

def decodeShift (s : Sexp) : Decode Shift := do
  let (name, args) ← asCtor s
  match name, args with
  | "Lsl", [] => .ok .Lsl
  | "Lsr", [] => .ok .Lsr
  | "Asr", [] => .ok .Asr
  | "Ror", [] => .ok .Ror
  | _, _ => .error "unknown shift operator"

def encodeWordLab : WordLab → Sexp
  | .Word w => ctor "Word" [word w]

def decodeWordLab (s : Sexp) : Decode WordLab := do
  let (name, args) ← asCtor s
  match name, args with
  | "Word", [w] => .ok (.Word (← decodeWord 64 w))
  | _, _ => .error "expected (Word machine-word)"

def encodeVarKind : Pan.VarKind → Sexp
  | .Local => ctor "Local" []
  | .Global => ctor "Global" []

def decodeVarKind (s : Sexp) : Decode Pan.VarKind := do
  let (name, args) ← asCtor s
  match name, args with
  | "Local", [] => .ok .Local
  | "Global", [] => .ok .Global
  | _, _ => .error "unknown variable kind"

def encodeOpSize : Pan.OpSize → Sexp
  | .Op8 => ctor "Op8" []
  | .OpW => ctor "OpW" []
  | .Op32 => ctor "Op32" []
  | .Op16 => ctor "Op16" []

def decodeOpSize (s : Sexp) : Decode Pan.OpSize := do
  let (name, args) ← asCtor s
  match name, args with
  | "Op8", [] => .ok .Op8
  | "OpW", [] => .ok .OpW
  | "Op32", [] => .ok .Op32
  | "Op16", [] => .ok .Op16
  | _, _ => .error "unknown shared-memory operation size"

def encodeMemop : Crep.Memop → Sexp
  | .Load => ctor "Load" []
  | .Store => ctor "Store" []
  | .Load8 => ctor "Load8" []
  | .Store8 => ctor "Store8" []
  | .Load16 => ctor "Load16" []
  | .Store16 => ctor "Store16" []
  | .Load32 => ctor "Load32" []
  | .Store32 => ctor "Store32" []

def decodeMemop (s : Sexp) : Decode Crep.Memop := do
  let (name, args) ← asCtor s
  match name, args with
  | "Load", [] => .ok .Load
  | "Store", [] => .ok .Store
  | "Load8", [] => .ok .Load8
  | "Store8", [] => .ok .Store8
  | "Load16", [] => .ok .Load16
  | "Store16", [] => .ok .Store16
  | "Load32", [] => .ok .Load32
  | "Store32", [] => .ok .Store32
  | _, _ => .error "unknown shared-memory operator"

namespace Pan

partial def encodeShape : Shape → Sexp
  | .One => ctor "One" []
  | .Comb shapes => ctor "Comb" [list (shapes.map encodeShape)]

partial def decodeShape (s : Sexp) : Decode Shape := do
  let (name, args) ← asCtor s
  match name, args with
  | "One", [] => .ok .One
  | "Comb", [ss] => .ok (.Comb (← (← asList ss).mapM decodeShape))
  | _, _ => .error "invalid shape"

partial def encodeExp : Exp → Sexp
  | .Const w => ctor "Const" [word w]
  | .Var kind name => ctor "Var" [encodeVarKind kind, str name]
  | .Struct es => ctor "Struct" [list (es.map encodeExp)]
  | .Field i e => ctor "Field" [nat i, encodeExp e]
  | .Load shape addr => ctor "Load" [encodeShape shape, encodeExp addr]
  | .Load32 addr => ctor "Load32" [encodeExp addr]
  | .LoadByte addr => ctor "LoadByte" [encodeExp addr]
  | .Op op es => ctor "Op" [encodeBinop op, list (es.map encodeExp)]
  | .PanopMul es => ctor "Panop" [ctor "Mul" [], list (es.map encodeExp)]
  | .Cmp cmp left right => ctor "Cmp" [encodeCmp cmp, encodeExp left, encodeExp right]
  | .Shift shift e n => ctor "Shift" [encodeShift shift, encodeExp e, nat n]
  | .BaseAddr => ctor "BaseAddr" []
  | .TopAddr => ctor "TopAddr" []
  | .BytesInWord => ctor "BytesInWord" []

partial def decodeExp (s : Sexp) : Decode Exp := do
  let (name, args) ← asCtor s
  match name, args with
  | "Const", [w] => .ok (.Const (← decodeWord 64 w))
  | "Var", [kind, v] => .ok (.Var (← decodeVarKind kind) (← asString v))
  | "Struct", [es] => .ok (.Struct (← (← asList es).mapM decodeExp))
  | "Field", [i, e] => .ok (.Field (← decodeNat i) (← decodeExp e))
  | "Load", [shape, addr] => .ok (.Load (← decodeShape shape) (← decodeExp addr))
  | "Load32", [addr] => .ok (.Load32 (← decodeExp addr))
  | "LoadByte", [addr] => .ok (.LoadByte (← decodeExp addr))
  | "Op", [op, es] => .ok (.Op (← decodeBinop op) (← (← asList es).mapM decodeExp))
  | "Panop", [op, es] =>
      match op with
      | .list [.atom "Mul"] => .ok (.PanopMul (← (← asList es).mapM decodeExp))
      | _ => .error "unknown Pancake operator"
  | "Cmp", [cmp, left, right] =>
      .ok (.Cmp (← decodeCmp cmp) (← decodeExp left) (← decodeExp right))
  | "Shift", [shift, e, n] =>
      .ok (.Shift (← decodeShift shift) (← decodeExp e) (← decodeNat n))
  | "BaseAddr", [] => .ok .BaseAddr
  | "TopAddr", [] => .ok .TopAddr
  | "BytesInWord", [] => .ok .BytesInWord
  | _, _ => .error s!"invalid Pancake expression: {name}"

partial def encodeValue : Value → Sexp
  | .Val value => ctor "Val" [encodeWordLab value]
  | .Struct values => ctor "Struct" [list (values.map encodeValue)]

partial def decodeValue (s : Sexp) : Decode Value := do
  let (name, args) ← asCtor s
  match name, args with
  | "Val", [value] => .ok (.Val (← decodeWordLab value))
  | "Struct", [values] => .ok (.Struct (← (← asList values).mapM decodeValue))
  | _, _ => .error "invalid Pancake value"

partial def encodeProg : Prog → Sexp
  | .Skip => ctor "Skip" []
  | .Dec v shape e body => ctor "Dec" [str v, encodeShape shape, encodeExp e, encodeProg body]
  | .Assign kind v source => ctor "Assign" [encodeVarKind kind, str v, encodeExp source]
  | .Store dest source => ctor "Store" [encodeExp dest, encodeExp source]
  | .Store32 dest source => ctor "Store32" [encodeExp dest, encodeExp source]
  | .StoreByte dest source => ctor "StoreByte" [encodeExp dest, encodeExp source]
  | .Seq first second => ctor "Seq" [encodeProg first, encodeProg second]
  | .If cond thenBranch elseBranch =>
      ctor "If" [encodeExp cond, encodeProg thenBranch, encodeProg elseBranch]
  | .While cond body => ctor "While" [encodeExp cond, encodeProg body]
  | .Break => ctor "Break" []
  | .Continue => ctor "Continue" []
  | .Call callType function args =>
      let encodeTarget : Option RetTarget → Sexp := option (fun target =>
        pair (encodeVarKind target.kind) (str target.name))
      let encodeHandler : Option (Name × Name × Prog) → Sexp := option (fun (event, var, body) =>
        .list [str event, str var, encodeProg body])
      let encodedCall := option (fun (call : Option RetTarget × Option (Name × Name × Prog)) =>
        pair (encodeTarget call.1) (encodeHandler call.2)) callType
      ctor "Call" [encodedCall, str function, list (args.map encodeExp)]
  | .DecCall v shape function args body =>
      ctor "DecCall" [str v, encodeShape shape, str function, list (args.map encodeExp), encodeProg body]
  | .ExtCall function ptr1 len1 ptr2 len2 =>
      ctor "ExtCall" [str function, encodeExp ptr1, encodeExp len1, encodeExp ptr2, encodeExp len2]
  | .Raise event value => ctor "Raise" [str event, encodeExp value]
  | .Return value => ctor "Return" [encodeExp value]
  | .ShMemLoad size kind v addr =>
      ctor "ShMemLoad" [encodeOpSize size, encodeVarKind kind, str v, encodeExp addr]
  | .ShMemStore size addr value => ctor "ShMemStore" [encodeOpSize size, encodeExp addr, encodeExp value]
  | .Tick => ctor "Tick" []
  | .Annot category text => ctor "Annot" [str category, str text]

partial def decodeProg (s : Sexp) : Decode Prog := do
  let (name, args) ← asCtor s
  match name, args with
  | "Skip", [] => .ok .Skip
  | "Dec", [v, shape, e, body] =>
      .ok (.Dec (← asString v) (← decodeShape shape) (← decodeExp e) (← decodeProg body))
  | "Assign", [kind, v, source] =>
      .ok (.Assign (← decodeVarKind kind) (← asString v) (← decodeExp source))
  | "Store", [dest, source] => .ok (.Store (← decodeExp dest) (← decodeExp source))
  | "Store32", [dest, source] => .ok (.Store32 (← decodeExp dest) (← decodeExp source))
  | "StoreByte", [dest, source] => .ok (.StoreByte (← decodeExp dest) (← decodeExp source))
  | "Seq", [first, second] => .ok (.Seq (← decodeProg first) (← decodeProg second))
  | "If", [cond, thenBranch, elseBranch] =>
      .ok (.If (← decodeExp cond) (← decodeProg thenBranch) (← decodeProg elseBranch))
  | "While", [cond, body] => .ok (.While (← decodeExp cond) (← decodeProg body))
  | "Break", [] => .ok .Break
  | "Continue", [] => .ok .Continue
  | "Call", [callType, function, argForms] => do
      let decodeTarget (s : Sexp) : Decode RetTarget := do
        let (kind, v) ← decodePair decodeVarKind asString s
        .ok ⟨kind, v⟩
      let decodeHandler (s : Sexp) : Decode (Name × Name × Prog) :=
        decodeTriple asString asString decodeProg s
      let decodeCallBody (s : Sexp) : Decode (Option RetTarget × Option (Name × Name × Prog)) :=
        decodePair (decodeOption decodeTarget) (decodeOption decodeHandler) s
      let ct ← decodeOption decodeCallBody callType
      .ok (.Call ct (← asString function) (← (← asList argForms).mapM decodeExp))
  | "DecCall", [v, shape, function, argForms, body] =>
      .ok (.DecCall (← asString v) (← decodeShape shape) (← asString function)
        (← (← asList argForms).mapM decodeExp) (← decodeProg body))
  | "ExtCall", [function, ptr1, len1, ptr2, len2] =>
      .ok (.ExtCall (← asString function) (← decodeExp ptr1) (← decodeExp len1)
        (← decodeExp ptr2) (← decodeExp len2))
  | "Raise", [event, value] => .ok (.Raise (← asString event) (← decodeExp value))
  | "Return", [value] => .ok (.Return (← decodeExp value))
  | "ShMemLoad", [size, kind, v, addr] =>
      .ok (.ShMemLoad (← decodeOpSize size) (← decodeVarKind kind) (← asString v) (← decodeExp addr))
  | "ShMemStore", [size, addr, value] =>
      .ok (.ShMemStore (← decodeOpSize size) (← decodeExp addr) (← decodeExp value))
  | "Tick", [] => .ok .Tick
  | "Annot", [category, text] => .ok (.Annot (← asString category) (← asString text))
  | _, _ => .error s!"invalid Pancake program: {name}"

end Pan

namespace Crep

partial def encodeExp : Exp → Sexp
  | .Const w => ctor "Const" [word w]
  | .Var v => ctor "Var" [nat v]
  | .Load addr => ctor "Load" [encodeExp addr]
  | .Load32 addr => ctor "Load32" [encodeExp addr]
  | .LoadByte addr => ctor "LoadByte" [encodeExp addr]
  | .LoadGlob addr => ctor "LoadGlob" [word addr]
  | .Op op es => ctor "Op" [encodeBinop op, list (es.map encodeExp)]
  | .CrepopMul es => ctor "Crepop" [ctor "Mul" [], list (es.map encodeExp)]
  | .Cmp cmp left right => ctor "Cmp" [encodeCmp cmp, encodeExp left, encodeExp right]
  | .Shift shift e n => ctor "Shift" [encodeShift shift, encodeExp e, nat n]
  | .BaseAddr => ctor "BaseAddr" []
  | .TopAddr => ctor "TopAddr" []

partial def decodeExp (s : Sexp) : Decode Exp := do
  let (name, args) ← asCtor s
  match name, args with
  | "Const", [w] => .ok (.Const (← decodeWord 64 w))
  | "Var", [v] => .ok (.Var (← decodeNat v))
  | "Load", [addr] => .ok (.Load (← decodeExp addr))
  | "Load32", [addr] => .ok (.Load32 (← decodeExp addr))
  | "LoadByte", [addr] => .ok (.LoadByte (← decodeExp addr))
  | "LoadGlob", [addr] => .ok (.LoadGlob (← decodeWord 5 addr))
  | "Op", [op, es] => .ok (.Op (← decodeBinop op) (← (← asList es).mapM decodeExp))
  | "Crepop", [op, es] =>
      match op with
      | .list [.atom "Mul"] => .ok (.CrepopMul (← (← asList es).mapM decodeExp))
      | _ => .error "unknown crepLang operator"
  | "Cmp", [cmp, left, right] =>
      .ok (.Cmp (← decodeCmp cmp) (← decodeExp left) (← decodeExp right))
  | "Shift", [shift, e, n] =>
      .ok (.Shift (← decodeShift shift) (← decodeExp e) (← decodeNat n))
  | "BaseAddr", [] => .ok .BaseAddr
  | "TopAddr", [] => .ok .TopAddr
  | _, _ => .error s!"invalid crepLang expression: {name}"

partial def encodeProg : Prog → Sexp
  | .Skip => ctor "Skip" []
  | .Dec v e body => ctor "Dec" [nat v, encodeExp e, encodeProg body]
  | .Assign v source => ctor "Assign" [nat v, encodeExp source]
  | .Store dest source => ctor "Store" [encodeExp dest, encodeExp source]
  | .Store32 dest source => ctor "Store32" [encodeExp dest, encodeExp source]
  | .StoreByte dest source => ctor "StoreByte" [encodeExp dest, encodeExp source]
  | .StoreGlob dest source => ctor "StoreGlob" [word dest, encodeExp source]
  | .Seq first second => ctor "Seq" [encodeProg first, encodeProg second]
  | .If cond thenBranch elseBranch =>
      ctor "If" [encodeExp cond, encodeProg thenBranch, encodeProg elseBranch]
  | .While cond body => ctor "While" [encodeExp cond, encodeProg body]
  | .Break => ctor "Break" []
  | .Continue => ctor "Continue" []
  | .Call returnPart function args =>
      let encodedPart := option (fun (part : ReturnPart) =>
        let encodeTarget := option nat part.1
        let encodeHandler := option (fun (handler : Word × Prog) =>
          pair (word handler.1) (encodeProg handler.2)) part.2.2
        .list [encodeTarget, encodeProg part.2.1, encodeHandler]) returnPart
      ctor "Call" [encodedPart, str function, list (args.map encodeExp)]
  | .ExtCall function ptr1 len1 ptr2 len2 =>
      ctor "ExtCall" [str function, nat ptr1, nat len1, nat ptr2, nat len2]
  | .Raise event => ctor "Raise" [word event]
  | .Return value => ctor "Return" [encodeExp value]
  | .ShMem op v addr => ctor "ShMem" [encodeMemop op, nat v, encodeExp addr]
  | .Tick => ctor "Tick" []

partial def decodeProg (s : Sexp) : Decode Prog := do
  let (name, args) ← asCtor s
  match name, args with
  | "Skip", [] => .ok .Skip
  | "Dec", [v, e, body] => .ok (.Dec (← decodeNat v) (← decodeExp e) (← decodeProg body))
  | "Assign", [v, source] => .ok (.Assign (← decodeNat v) (← decodeExp source))
  | "Store", [dest, source] => .ok (.Store (← decodeExp dest) (← decodeExp source))
  | "Store32", [dest, source] => .ok (.Store32 (← decodeExp dest) (← decodeExp source))
  | "StoreByte", [dest, source] => .ok (.StoreByte (← decodeExp dest) (← decodeExp source))
  | "StoreGlob", [dest, source] => .ok (.StoreGlob (← decodeWord 5 dest) (← decodeExp source))
  | "Seq", [first, second] => .ok (.Seq (← decodeProg first) (← decodeProg second))
  | "If", [cond, thenBranch, elseBranch] =>
      .ok (.If (← decodeExp cond) (← decodeProg thenBranch) (← decodeProg elseBranch))
  | "While", [cond, body] => .ok (.While (← decodeExp cond) (← decodeProg body))
  | "Break", [] => .ok .Break
  | "Continue", [] => .ok .Continue
  | "Call", [returnPart, function, argForms] => do
      let decodePart (s : Sexp) : Decode ReturnPart :=
        decodeTriple (decodeOption decodeNat) decodeProg
          (decodeOption (decodePair (decodeWord 64) decodeProg)) s
      let part ← decodeOption decodePart returnPart
      .ok (.Call part (← asString function) (← (← asList argForms).mapM decodeExp))
  | "ExtCall", [function, ptr1, len1, ptr2, len2] =>
      .ok (.ExtCall (← asString function) (← decodeNat ptr1) (← decodeNat len1)
        (← decodeNat ptr2) (← decodeNat len2))
  | "Raise", [event] => .ok (.Raise (← decodeWord 64 event))
  | "Return", [value] => .ok (.Return (← decodeExp value))
  | "ShMem", [op, v, addr] =>
      .ok (.ShMem (← decodeMemop op) (← decodeNat v) (← decodeExp addr))
  | "Tick", [] => .ok .Tick
  | _, _ => .error s!"invalid crepLang program: {name}"

end Crep
end PanZk.Pancake
