import PanZk.Pancake.Machine

namespace PanZk.Pancake.Crep

abbrev EvalResult := Decode (Option CrepResult × CrepState)

def emptyLocals (s : CrepState) : CrepState := {s with locals := []}
def decClock (s : CrepState) : CrepState := {s with clock := s.clock - 1}
def fixClock (old new : CrepState) : CrepState := {new with clock := min old.clock new.clock}

def restoreLocal (original : List (Nat × WordLab)) (v : Nat)
    (locals : List (Nat × WordLab)) : List (Nat × WordLab) :=
  match lookup v original with
  | none => erase v locals
  | some value => insert v value locals

def lookupCode (code : List (Name × Function)) (name : Name) (args : List WordLab) :
    Option (Prog × List (Nat × WordLab)) := do
  let function ← lookup name code
  if function.params.length == args.length && allDistinct function.params then
    some (function.body, function.params.zip args)
  else
    none

mutual
def evalList (s : CrepState) : List Exp → Option (List WordLab)
  | [] => some []
  | e :: es => do
    let value ← eval s e
    let values ← evalList s es
    some (value :: values)

def eval (s : CrepState) (e : Exp) : Option WordLab :=
  match e with
  | .Const w => some (.Word w)
  | .Var v => lookup v s.locals
  | .Load addr => do
    let address ← eval s addr
    match address with
    | .Word w => memLoadWord s.memaddrs s.memory w
  | .Load32 addr => do
    let address ← eval s addr
    match address with
    | .Word w => do
      let value ← memLoad32 s.memaddrs s.memory s.be w
      some (.Word (BitVec.ofNat 64 value.toNat))
  | .LoadByte addr => do
    let address ← eval s addr
    match address with
    | .Word w => do
      let value ← memLoadByte s.memaddrs s.memory s.be w
      some (.Word (BitVec.ofNat 64 value.toNat))
  | .LoadGlob addr => lookup addr s.globals
  | .Op op args => do
    let values ← evalList s args
    let words := values.map (fun value => match value with | .Word w => w)
    let result ← wordOp op words
    some (.Word result)
  | .CrepopMul args => do
    let values ← evalList s args
    let words := values.map (fun value => match value with | .Word w => w)
    let result ← wordMul words
    some (.Word result)
  | .Cmp cmp left right => do
    let l ← eval s left
    let r ← eval s right
    match l, r with
    | .Word lw, .Word rw => some (.Word (boolWord (wordCmp cmp lw rw)))
  | .Shift shift value amount => do
    let v ← eval s value
    match v with
    | .Word w => do
      let result ← wordShift shift w amount
      some (.Word result)
  | .BaseAddr => some (.Word s.base_addr)
  | .TopAddr => some (.Word s.top_addr)
end

def evaluate (prog : Prog) (s : CrepState) : EvalResult := do
  match prog with
  | .Skip => .ok (none, s)
  | .Dec v e body =>
      match eval s e with
      | none => .ok (some .Error, s)
      | some value =>
          let (result, st) ← evaluate body {s with locals := insert v value s.locals}
          .ok (result, {st with locals := restoreLocal s.locals v st.locals})
  | .Assign v source =>
      match eval s source with
      | none => .ok (some .Error, s)
      | some value =>
          match lookup v s.locals with
          | some _ => .ok (none, {s with locals := insert v value s.locals})
          | none => .ok (some .Error, s)
  | .Store dest source =>
      match eval s dest, eval s source with
      | some (.Word addr), some value =>
          match memStoreWord s.memaddrs s.memory addr value with
          | some memory => .ok (none, {s with memory := memory})
          | none => .ok (some .Error, s)
      | _, _ => .ok (some .Error, s)
  | .Store32 dest source =>
      match eval s dest, eval s source with
      | some (.Word addr), some (.Word value) =>
          match memStore32 s.memaddrs s.memory s.be addr value with
          | some memory => .ok (none, {s with memory := memory})
          | none => .ok (some .Error, s)
      | _, _ => .ok (some .Error, s)
  | .StoreByte dest source =>
      match eval s dest, eval s source with
      | some (.Word addr), some (.Word value) =>
          match memStoreByte s.memaddrs s.memory s.be addr (BitVec.ofNat 8 value.toNat) with
          | some memory => .ok (none, {s with memory := memory})
          | none => .ok (some .Error, s)
      | _, _ => .ok (some .Error, s)
  | .StoreGlob dest source =>
      match eval s source with
      | some value => .ok (none, {s with globals := insert dest value s.globals})
      | none => .ok (some .Error, s)
  | .Seq first second =>
      let (result, rawState) ← evaluate first s
      let st := fixClock s rawState
      match result with
      | none => evaluate second st
      | some _ => .ok (result, st)
  | .If cond thenBranch elseBranch =>
      match eval s cond with
      | some (.Word value) => evaluate (if value != 0 then thenBranch else elseBranch) s
      | _ => .ok (some .Error, s)
  | .Break => .ok (some .Break, s)
  | .Continue => .ok (some .Continue, s)
  | .While cond body =>
      match eval s cond with
      | some (.Word value) =>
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
      | some result => .ok (some (.Return result), emptyLocals s)
      | none => .ok (some .Error, s)
  | .Raise event => .ok (some (.Exception event), emptyLocals s)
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
                    | some (none, continuation, _) =>
                        evaluate continuation {st with locals := s.locals}
                    | some (some target, continuation, _) =>
                        match lookup target s.locals with
                        | some _ => evaluate continuation {st with locals := insert target returnValue s.locals}
                        | none => .ok (some .Error, st)
                | some (.Exception event) =>
                    match returnPart with
                    | none => .ok (some (.Exception event), emptyLocals st)
                    | some (_, _, none) => .ok (some (.Exception event), emptyLocals st)
                    | some (_, _, some (expected, handler)) =>
                        if event == expected then evaluate handler {st with locals := s.locals}
                        else .ok (some (.Exception event), emptyLocals st)
                | some result => .ok (some result, emptyLocals st)
  | .ExtCall function ptr1 len1 ptr2 len2 =>
      match lookup len1 s.locals, lookup ptr1 s.locals, lookup len2 s.locals, lookup ptr2 s.locals with
      | some (.Word confLen), some (.Word confPtr), some (.Word arrayLen), some (.Word arrayPtr) =>
          match readBytes s.memaddrs s.memory s.be confPtr confLen.toNat,
            readBytes s.memaddrs s.memory s.be arrayPtr arrayLen.toNat with
          | some conf, some bytes =>
              let oracle := deterministicOracle s.ffi function conf bytes
              let memory := writeBytes s.memaddrs s.be arrayPtr oracle.bytes s.memory
              .ok (none, {s with memory := memory, ffi := oracle.counter, io_events := s.io_events ++ [oracle.event]})
          | _, _ => .ok (some .Error, s)
      | _, _, _, _ => .ok (some .Error, s)
  | .ShMem _ _ _ => .error "shared-memory execution has no deterministic FORMAT oracle"
termination_by (s.clock, sizeOf prog)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def, fixClock, decClock, Nat.min_def]
  all_goals (try split) <;> simp_all <;> omega

end PanZk.Pancake.Crep
