import PanZk.Pancake.Crep

namespace PanZk.Pancake.Pan

abbrev EvalResult := Decode (Option PanResult × PanState)

def valWord (w : Word) : Value := .Val (.Word w)

def emptyLocals (s : PanState) : PanState := {s with locals := []}
def decClock (s : PanState) : PanState := {s with clock := s.clock - 1}
def fixClock (old new : PanState) : PanState := {new with clock := min old.clock new.clock}

instance : Nonempty Shape := ⟨.One⟩

def shapeOf : Value → Shape
  | .Val (.Word _) => .One
  | .Struct values => .Comb (values.map shapeOf)

def sizeOfShape : Shape → Nat
  | .One => 1
  | .Comb shapes => shapes.foldl (fun total shape => total + sizeOfShape shape) 0

mutual
/-- Equality of shapes. The derived `BEq Shape` is opaque (shapes are a nested inductive), so
the evaluator compares shapes with this structural test instead. -/
def shapeEq : Shape → Shape → Bool
  | .One, .One => true
  | .Comb xs, .Comb ys => shapesEq xs ys
  | _, _ => false

def shapesEq : List Shape → List Shape → Bool
  | [], [] => true
  | x :: xs, y :: ys => shapeEq x y && shapesEq xs ys
  | _, _ => false
end

def asWord : Value → Option Word
  | .Val (.Word w) => some w
  | .Struct _ => none

def flatten : Value → List WordLab
  | .Val value => [value]
  | .Struct values => values.foldr (fun value rest => flatten value ++ rest) []

def restoreLocal (original : List (Name × Value)) (v : Name)
    (locals : List (Name × Value)) : List (Name × Value) :=
  match lookup v original with
  | none => erase v locals
  | some value => insert v value locals

def lookupKVar (kind : VarKind) (name : Name) (s : PanState) : Option Value :=
  match kind with
  | .Local => lookup name s.locals
  | .Global => lookup name s.globals

def setKVar (kind : VarKind) (name : Name) (value : Value) (s : PanState) : PanState :=
  match kind with
  | .Local => {s with locals := insert name value s.locals}
  | .Global => {s with globals := insert name value s.globals}

def isValidValue (s : PanState) (kind : VarKind) (name : Name) (value : Value) : Bool :=
  match lookupKVar kind name s with
  | some old => shapeEq (shapeOf value) (shapeOf old)
  | none => false

def lookupCode (code : List (Name × Function)) (name : Name) (args : List Value) :
    Option (Prog × List (Name × Value)) := do
  let function ← lookup name code
  if allDistinct (function.params.map Param.name) &&
      function.params.length == args.length &&
      (function.params.zip args).all (fun item => shapeEq item.1.shape (shapeOf item.2)) then
    some (function.body, (function.params.map Param.name).zip args)
  else
    none

def memLoad (shape : Shape) (addr : Word) (memaddrs : List Word)
    (memory : List (Word × WordLab)) : Option Value :=
  match shape with
  | .One => do
    let value ← memLoadWord memaddrs memory addr
    some (.Val value)
  | .Comb shapes => do
    let values ← memLoadList shapes addr memaddrs memory
    some (.Struct values)
where
  memLoadList : List Shape → Word → List Word → List (Word × WordLab) → Option (List Value)
    | [], _, _, _ => some []
    | shape :: rest, addr, memaddrs, memory => do
      let value ← memLoad shape addr memaddrs memory
      let values ← memLoadList rest (addr + 8 * BitVec.ofNat 64 (sizeOfShape shape)) memaddrs memory
      some (value :: values)

def memStores (addr : Word) (values : List WordLab) (memaddrs : List Word)
    (memory : List (Word × WordLab)) : Option (List (Word × WordLab)) :=
  match values with
  | [] => some memory
  | value :: rest => do
    let updated ← memStoreWord memaddrs memory addr value
    memStores (addr + 8) rest memaddrs updated

mutual
def evalList (s : PanState) : List Exp → Option (List Value)
  | [] => some []
  | e :: es => do
    let value ← eval s e
    let values ← evalList s es
    some (value :: values)

def eval (s : PanState) (e : Exp) : Option Value :=
  match e with
  | .Const w => some (valWord w)
  | .Var kind name => lookupKVar kind name s
  | .Struct es => do
    let values ← evalList s es
    some (.Struct values)
  | .Field index exp => do
    let value ← eval s exp
    match value with
    | .Struct values => values[index]?
    | _ => none
  | .Load shape addr => do
    let address ← eval s addr
    match address with
    | .Val (.Word w) => memLoad shape w s.memaddrs s.memory
    | _ => none
  | .Load32 addr => do
    let address ← eval s addr
    match address with
    | .Val (.Word w) => do
      let value ← memLoad32 s.memaddrs s.memory s.be w
      some (valWord (BitVec.ofNat 64 value.toNat))
    | _ => none
  | .LoadByte addr => do
    let address ← eval s addr
    match address with
    | .Val (.Word w) => do
      let value ← memLoadByte s.memaddrs s.memory s.be w
      some (valWord (BitVec.ofNat 64 value.toNat))
    | _ => none
  | .Op op args => do
    let values ← evalList s args
    let words ← values.mapM asWord
    let result ← wordOp op words
    some (valWord result)
  | .PanopMul args => do
    let values ← evalList s args
    let words ← values.mapM asWord
    let result ← wordMul words
    some (valWord result)
  | .Cmp cmp left right => do
    let l ← eval s left >>= asWord
    let r ← eval s right >>= asWord
    some (valWord (boolWord (wordCmp cmp l r)))
  | .Shift shift value amount => do
    let v ← eval s value >>= asWord
    let result ← wordShift shift v amount
    some (valWord result)
  | .BaseAddr => some (valWord s.base_addr)
  | .TopAddr => some (valWord s.top_addr)
  | .BytesInWord => some (valWord 8)
end

def evaluate (prog : Prog) (s : PanState) : EvalResult := do
  match prog with
  | .Skip | .Annot _ _ => .ok (none, s)
  | .Dec v _ e body =>
      match eval s e with
      | none => .ok (some .Error, s)
      | some value =>
          let (result, st) ← evaluate body {s with locals := insert v value s.locals}
          .ok (result, {st with locals := restoreLocal s.locals v st.locals})
  | .Assign kind v source =>
      match eval s source with
      | some value =>
          if isValidValue s kind v value then .ok (none, setKVar kind v value s)
          else .ok (some .Error, s)
      | none => .ok (some .Error, s)
  | .Store dest source =>
      match eval s dest, eval s source with
      | some (Value.Val (.Word addr)), some value =>
          match memStores addr (flatten value) s.memaddrs s.memory with
          | some memory => .ok (none, {s with memory := memory})
          | none => .ok (some .Error, s)
      | _, _ => .ok (some .Error, s)
  | .Store32 dest source =>
      match eval s dest >>= asWord, eval s source >>= asWord with
      | some addr, some value =>
          match memStore32 s.memaddrs s.memory s.be addr value with
          | some memory => .ok (none, {s with memory := memory})
          | none => .ok (some .Error, s)
      | _, _ => .ok (some .Error, s)
  | .StoreByte dest source =>
      match eval s dest >>= asWord, eval s source >>= asWord with
      | some addr, some value =>
          match memStoreByte s.memaddrs s.memory s.be addr (BitVec.ofNat 8 value.toNat) with
          | some memory => .ok (none, {s with memory := memory})
          | none => .ok (some .Error, s)
      | _, _ => .ok (some .Error, s)
  | .Seq first second =>
      let (result, rawState) ← evaluate first s
      let st := fixClock s rawState
      match result with
      | none => evaluate second st
      | some _ => .ok (result, st)
  | .If cond thenBranch elseBranch =>
      match eval s cond with
      | some (Value.Val (.Word value)) => evaluate (if value != 0 then thenBranch else elseBranch) s
      | _ => .ok (some .Error, s)
  | .Break => .ok (some .Break, s)
  | .Continue => .ok (some .Continue, s)
  | .While cond body =>
      match eval s cond with
      | some (Value.Val (.Word value)) =>
          if value == 0 then .ok (none, s)
          else if s.clock == 0 then .ok (some .TimeOut, emptyLocals s)
          else
            let clocked := decClock s
            let (result, rawState) ← evaluate body clocked
            let st := fixClock clocked rawState
            match result with
            | some .Continue | none => evaluate (.While cond body) st
            | some .Break => .ok (none, st)
            | _ => .ok (result, st)
      | _ => .ok (some .Error, s)
  | .Return value =>
      match eval s value with
      | some result =>
          if sizeOfShape (shapeOf result) ≤ 32 then .ok (some (.Return result), emptyLocals s)
          else .ok (some .Error, s)
      | none => .ok (some .Error, s)
  | .Raise event value =>
      match lookup event s.eshapes, eval s value with
      | some shape, some result =>
          if shapeEq (shapeOf result) shape && sizeOfShape (shapeOf result) ≤ 32 then
            .ok (some (.Exception event result), emptyLocals s)
          else .ok (some .Error, s)
      | _, _ => .ok (some .Error, s)
  | .Tick =>
      if s.clock == 0 then .ok (some .TimeOut, emptyLocals s)
      else .ok (none, decClock s)
  | .Call returnPart function args =>
      match evalList s args with
      | none => .ok (some .Error, s)
      | some values =>
          match lookupCode s.code function values with
          | none => .ok (some .Error, s)
          | some (body, newLocals) =>
              if s.clock == 0 then .ok (some .TimeOut, emptyLocals s)
              else
                let calleeState := {decClock s with locals := newLocals}
                let (calleeResult, rawState) ← evaluate body calleeState
                let st := fixClock calleeState rawState
                match calleeResult with
                | none | some .Break | some .Continue => .ok (some .Error, st)
                | some (.Return returnValue) =>
                    match returnPart with
                    | none => .ok (some (.Return returnValue), emptyLocals st)
                    | some (none, _) => .ok (none, {st with locals := s.locals})
                    | some (some target, _) =>
                        if isValidValue s target.kind target.name returnValue then
                          .ok (none, setKVar target.kind target.name returnValue {st with locals := s.locals})
                        else .ok (some .Error, st)
                | some (.Exception event exceptionValue) =>
                    match returnPart with
                    | none => .ok (some (.Exception event exceptionValue), emptyLocals st)
                    | some (_, none) => .ok (some (.Exception event exceptionValue), emptyLocals st)
                    | some (_, some (expected, var, handler)) =>
                        if event == expected then
                          match lookup event s.eshapes with
                          | some shape =>
                              if shapeEq (shapeOf exceptionValue) shape && isValidValue s .Local var exceptionValue then
                                evaluate handler (setKVar .Local var exceptionValue {st with locals := s.locals})
                              else .ok (some .Error, st)
                          | none => .ok (some .Error, st)
                        else .ok (some (.Exception event exceptionValue), emptyLocals st)
                | some result => .ok (some result, emptyLocals st)
  | .DecCall returnVar shape function args continuation =>
      match evalList s args with
      | none => .ok (some .Error, s)
      | some values =>
          match lookupCode s.code function values with
          | none => .ok (some .Error, s)
          | some (body, newLocals) =>
              if s.clock == 0 then .ok (some .TimeOut, emptyLocals s)
              else
                let calleeState := {decClock s with locals := newLocals}
                let (calleeResult, rawState) ← evaluate body calleeState
                let st := fixClock calleeState rawState
                match calleeResult with
                | none | some .Break | some .Continue => .ok (some .Error, st)
                | some (.Return returnValue) =>
                    if shapeEq (shapeOf returnValue) shape then
                      let (result, finalState) ← evaluate continuation
                        (setKVar .Local returnVar returnValue {st with locals := s.locals})
                      .ok (result, {finalState with
                        locals := restoreLocal s.locals returnVar finalState.locals})
                    else .ok (some .Error, st)
                | some result => .ok (some result, emptyLocals st)
  | .ExtCall function ptr1 len1 ptr2 len2 =>
      match eval s ptr1 >>= asWord, eval s len1 >>= asWord,
        eval s ptr2 >>= asWord, eval s len2 >>= asWord with
      | some confPtr, some confLen, some arrayPtr, some arrayLen =>
          match readBytes s.memaddrs s.memory s.be confPtr confLen.toNat,
            readBytes s.memaddrs s.memory s.be arrayPtr arrayLen.toNat with
          | some conf, some bytes =>
              let oracle := deterministicOracle s.ffi function conf bytes
              let memory := writeBytes s.memaddrs s.be arrayPtr oracle.bytes s.memory
              .ok (none, {s with memory := memory, ffi := oracle.counter, io_events := s.io_events ++ [oracle.event]})
          | _, _ => .ok (some .Error, s)
      | _, _, _, _ => .ok (some .Error, s)
  | .ShMemLoad _ _ _ _ | .ShMemStore _ _ _ =>
      .error "shared-memory execution has no deterministic FORMAT oracle"
termination_by (s.clock, sizeOf prog)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def, fixClock, decClock, setKVar, Nat.min_def]
  all_goals (try split) <;> simp_all <;> omega

end PanZk.Pancake.Pan
