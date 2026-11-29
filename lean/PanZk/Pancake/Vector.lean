import Init.Data.List.Sort
import PanZk.Pancake.Codec

namespace PanZk.Pancake

def lookup [BEq α] (key : α) : List (α × β) → Option β
  | [] => none
  | (k, v) :: rest => if key == k then some v else lookup key rest

def insert [BEq α] (key : α) (value : β) : List (α × β) → List (α × β)
  | [] => [(key, value)]
  | (k, old) :: rest =>
      if key == k then (key, value) :: rest else (k, old) :: insert key value rest

def erase [BEq α] (key : α) : List (α × β) → List (α × β)
  | [] => []
  | (k, v) :: rest => if key == k then rest else (k, v) :: erase key rest

def allDistinct [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => x == y)) && allDistinct xs

def strictlySorted (less : α → α → Bool) : List α → Bool
  | [] | [_] => true
  | x :: y :: rest => less x y && strictlySorted less (y :: rest)

def wordLess (a b : Word) : Bool := a.toNat < b.toNat
def natLess (a b : Nat) : Bool := a < b
def word5Less (a b : BitVec 5) : Bool := a.toNat < b.toNat

def nameLess (a b : String) : Bool :=
  let rec go : List Char → List Char → Bool
    | [], [] => false
    | [], _ :: _ => true
    | _ :: _, [] => false
    | x :: xs, y :: ys => if x.toNat == y.toNat then go xs ys else x.toNat < y.toNat
  go a.toList b.toList

def sortByKey (less : α → α → Bool) (entries : List (α × β)) : List (α × β) :=
  entries.mergeSort (fun a b => less a.1 b.1)

def validMap (less : α → α → Bool) (entries : List (α × β)) : Bool :=
  strictlySorted less (entries.map Prod.fst)

def encodeMap (less : α → α → Bool) (encodeKey : α → Sexp) (encodeValue : β → Sexp)
    (entries : List (α × β)) : Sexp :=
  list ((sortByKey less entries).map (fun entry => pair (encodeKey entry.1) (encodeValue entry.2)))

def decodeMap (less : α → α → Bool) (decodeKey : Sexp → Decode α) (decodeValue : Sexp → Decode β)
    (s : Sexp) : Decode (List (α × β)) := do
  let entries ← (← asList s).mapM (decodePair decodeKey decodeValue)
  if validMap less entries then .ok entries
  else .error "finite-map entries are not strictly sorted by key"

structure CrepState where
  locals : List (Nat × WordLab)
  globals : List (BitVec 5 × WordLab)
  memaddrs : List Word
  memory : List (Word × WordLab)
  sh_memaddrs : List Word
  clock : Nat
  be : Bool
  base_addr : Word
  top_addr : Word
  code : List (Name × Crep.Function)
  ffi : Nat
  io_events : List IOEvent
  deriving BEq, Repr

structure PanState where
  locals : List (Name × Pan.Value)
  globals : List (Name × Pan.Value)
  eshapes : List (Name × Pan.Shape)
  memaddrs : List Word
  memory : List (Word × WordLab)
  sh_memaddrs : List Word
  clock : Nat
  be : Bool
  base_addr : Word
  top_addr : Word
  code : List (Name × Pan.Function)
  ffi : Nat
  io_events : List IOEvent
  deriving BEq, Repr

def encodeFFIName : FFIName → Sexp
  | .ExtCall name => ctor "ExtCall" [str name]
  | .SharedMemRead => ctor "SharedMem" [ctor "MappedRead" []]
  | .SharedMemWrite => ctor "SharedMem" [ctor "MappedWrite" []]

def decodeFFIName (s : Sexp) : Decode FFIName := do
  let (name, args) ← asCtor s
  match name, args with
  | "ExtCall", [function] => .ok (.ExtCall (← asString function))
  | "SharedMem", [.list [.atom "MappedRead"]] => .ok .SharedMemRead
  | "SharedMem", [.list [.atom "MappedWrite"]] => .ok .SharedMemWrite
  | _, _ => .error "invalid FFI name"

def encodeIOEvent (event : IOEvent) : Sexp :=
  ctor "IO_event" [encodeFFIName event.name, list (event.conf.map word),
    list (event.bytes.map (fun entry => pair (word entry.1) (word entry.2)))]

def decodeIOEvent (s : Sexp) : Decode IOEvent := do
  let (name, args) ← asCtor s
  match name, args with
  | "IO_event", [ffiName, conf, bytes] =>
      .ok ⟨← decodeFFIName ffiName, ← (← asList conf).mapM (decodeWord 8),
        ← (← asList bytes).mapM (decodePair (decodeWord 8) (decodeWord 8))⟩
  | _, _ => .error "invalid I/O event"

def encodeFFIOutcome : FFIOutcome → Sexp
  | .FFI_failed => ctor "FFI_failed" []
  | .FFI_diverged => ctor "FFI_diverged" []

def decodeFFIOutcome (s : Sexp) : Decode FFIOutcome := do
  let (name, args) ← asCtor s
  match name, args with
  | "FFI_failed", [] => .ok .FFI_failed
  | "FFI_diverged", [] => .ok .FFI_diverged
  | _, _ => .error "invalid FFI outcome"

def encodeFinalEvent (event : FinalEvent) : Sexp :=
  ctor "Final_event" [encodeFFIName event.name, list (event.conf.map word),
    list (event.bytes.map word), encodeFFIOutcome event.outcome]

def decodeFinalEvent (s : Sexp) : Decode FinalEvent := do
  let (name, args) ← asCtor s
  match name, args with
  | "Final_event", [ffiName, conf, bytes, outcome] =>
      .ok ⟨← decodeFFIName ffiName, ← (← asList conf).mapM (decodeWord 8),
        ← (← asList bytes).mapM (decodeWord 8), ← decodeFFIOutcome outcome⟩
  | _, _ => .error "invalid final FFI event"

def encodeCrepResult : CrepResult → Sexp
  | .Error => ctor "Error" []
  | .TimeOut => ctor "TimeOut" []
  | .Break => ctor "Break" []
  | .Continue => ctor "Continue" []
  | .Return value => ctor "Return" [encodeWordLab value]
  | .Exception event => ctor "Exception" [word event]
  | .FinalFFI event => ctor "FinalFFI" [encodeFinalEvent event]

def decodeCrepResult (s : Sexp) : Decode CrepResult := do
  let (name, args) ← asCtor s
  match name, args with
  | "Error", [] => .ok .Error
  | "TimeOut", [] => .ok .TimeOut
  | "Break", [] => .ok .Break
  | "Continue", [] => .ok .Continue
  | "Return", [value] => .ok (.Return (← decodeWordLab value))
  | "Exception", [event] => .ok (.Exception (← decodeWord 64 event))
  | "FinalFFI", [event] => .ok (.FinalFFI (← decodeFinalEvent event))
  | _, _ => .error "invalid crepLang result"

def encodePanResult : PanResult → Sexp
  | .Error => ctor "Error" []
  | .TimeOut => ctor "TimeOut" []
  | .Break => ctor "Break" []
  | .Continue => ctor "Continue" []
  | .Return value => ctor "Return" [Pan.encodeValue value]
  | .Exception event value => ctor "Exception" [str event, Pan.encodeValue value]
  | .FinalFFI event => ctor "FinalFFI" [encodeFinalEvent event]

def decodePanResult (s : Sexp) : Decode PanResult := do
  let (name, args) ← asCtor s
  match name, args with
  | "Error", [] => .ok .Error
  | "TimeOut", [] => .ok .TimeOut
  | "Break", [] => .ok .Break
  | "Continue", [] => .ok .Continue
  | "Return", [value] => .ok (.Return (← Pan.decodeValue value))
  | "Exception", [event, value] => .ok (.Exception (← asString event) (← Pan.decodeValue value))
  | "FinalFFI", [event] => .ok (.FinalFFI (← decodeFinalEvent event))
  | _, _ => .error "invalid Pancake result"

def encodeCrepFunction (function : Crep.Function) : Sexp :=
  pair (list (function.params.map nat)) (Crep.encodeProg function.body)

def decodeCrepFunction (s : Sexp) : Decode Crep.Function := do
  let (params, body) ← decodePair asList Crep.decodeProg s
  .ok ⟨← params.mapM decodeNat, body⟩

def encodePanParam (param : Pan.Param) : Sexp :=
  pair (str param.name) (Pan.encodeShape param.shape)

def decodePanParam (s : Sexp) : Decode Pan.Param := do
  let (name, shape) ← decodePair asString Pan.decodeShape s
  .ok ⟨name, shape⟩

def encodePanFunction (function : Pan.Function) : Sexp :=
  pair (list (function.params.map encodePanParam)) (Pan.encodeProg function.body)

def decodePanFunction (s : Sexp) : Decode Pan.Function := do
  let (params, body) ← decodePair asList Pan.decodeProg s
  .ok ⟨← params.mapM decodePanParam, body⟩

def field (name : String) (value : Sexp) : Sexp := pair (.atom name) value

def takeField (name : String) : List Sexp → Decode (Sexp × List Sexp)
  | .list [.atom actual, value] :: rest =>
      if actual == name then .ok (value, rest)
      else .error s!"expected field {name}, found {actual}"
  | _ => .error s!"expected field {name}"

def encodeMemory (memory : List (Word × WordLab)) : Sexp :=
  list (memory.map (fun entry => pair (word entry.1) (encodeWordLab entry.2)))

def decodeMemory (memaddrs : List Word) (s : Sexp) : Decode (List (Word × WordLab)) := do
  let memory ← (← asList s).mapM (decodePair (decodeWord 64) decodeWordLab)
  if memory.map Prod.fst == memaddrs then .ok memory
  else .error "memory entries do not exactly match memaddrs"

def decodeWordSet (s : Sexp) : Decode (List Word) := do
  let addrs ← (← asList s).mapM (decodeWord 64)
  if strictlySorted wordLess addrs then .ok addrs
  else .error "word set is not strictly sorted"

def encodeCrepState (s : CrepState) : Sexp :=
  ctor "state" [
    field "locals" (encodeMap natLess nat encodeWordLab s.locals),
    field "globals" (encodeMap word5Less word encodeWordLab s.globals),
    field "memaddrs" (list (s.memaddrs.map word)),
    field "memory" (encodeMemory s.memory),
    field "sh_memaddrs" (list (s.sh_memaddrs.map word)),
    field "clock" (nat s.clock),
    field "be" (encodeBool s.be),
    field "base_addr" (word s.base_addr),
    field "top_addr" (word s.top_addr),
    field "code" (encodeMap nameLess str encodeCrepFunction s.code),
    field "ffi" (nat s.ffi),
    field "io_events" (list (s.io_events.map encodeIOEvent))]

def decodeCrepState (s : Sexp) : Decode CrepState := do
  let (name, fields) ← asCtor s
  if name != "state" then .error "expected state" else do
    let (localsF, rest) ← takeField "locals" fields
    let (globalsF, rest) ← takeField "globals" rest
    let (memaddrsF, rest) ← takeField "memaddrs" rest
    let (memoryF, rest) ← takeField "memory" rest
    let (shMemaddrsF, rest) ← takeField "sh_memaddrs" rest
    let (clockF, rest) ← takeField "clock" rest
    let (beF, rest) ← takeField "be" rest
    let (baseF, rest) ← takeField "base_addr" rest
    let (topF, rest) ← takeField "top_addr" rest
    let (codeF, rest) ← takeField "code" rest
    let (ffiF, rest) ← takeField "ffi" rest
    let (eventsF, rest) ← takeField "io_events" rest
    if !rest.isEmpty then .error "trailing state fields" else do
      let locals ← decodeMap natLess decodeNat decodeWordLab localsF
      let globals ← decodeMap word5Less (decodeWord 5) decodeWordLab globalsF
      let memaddrs ← decodeWordSet memaddrsF
      let memory ← decodeMemory memaddrs memoryF
      let shMemaddrs ← decodeWordSet shMemaddrsF
      let code ← decodeMap nameLess asString decodeCrepFunction codeF
      .ok ⟨locals, globals, memaddrs, memory, shMemaddrs, ← decodeNat clockF,
        ← decodeBool beF, ← decodeWord 64 baseF, ← decodeWord 64 topF, code,
        ← decodeNat ffiF, ← (← asList eventsF).mapM decodeIOEvent⟩

def encodePanState (s : PanState) : Sexp :=
  ctor "state" [
    field "locals" (encodeMap nameLess str Pan.encodeValue s.locals),
    field "globals" (encodeMap nameLess str Pan.encodeValue s.globals),
    field "eshapes" (encodeMap nameLess str Pan.encodeShape s.eshapes),
    field "memaddrs" (list (s.memaddrs.map word)),
    field "memory" (encodeMemory s.memory),
    field "sh_memaddrs" (list (s.sh_memaddrs.map word)),
    field "clock" (nat s.clock),
    field "be" (encodeBool s.be),
    field "base_addr" (word s.base_addr),
    field "top_addr" (word s.top_addr),
    field "code" (encodeMap nameLess str encodePanFunction s.code),
    field "ffi" (nat s.ffi),
    field "io_events" (list (s.io_events.map encodeIOEvent))]

def decodePanState (s : Sexp) : Decode PanState := do
  let (name, fields) ← asCtor s
  if name != "state" then .error "expected state" else do
    let (localsF, rest) ← takeField "locals" fields
    let (globalsF, rest) ← takeField "globals" rest
    let (eshapesF, rest) ← takeField "eshapes" rest
    let (memaddrsF, rest) ← takeField "memaddrs" rest
    let (memoryF, rest) ← takeField "memory" rest
    let (shMemaddrsF, rest) ← takeField "sh_memaddrs" rest
    let (clockF, rest) ← takeField "clock" rest
    let (beF, rest) ← takeField "be" rest
    let (baseF, rest) ← takeField "base_addr" rest
    let (topF, rest) ← takeField "top_addr" rest
    let (codeF, rest) ← takeField "code" rest
    let (ffiF, rest) ← takeField "ffi" rest
    let (eventsF, rest) ← takeField "io_events" rest
    if !rest.isEmpty then .error "trailing state fields" else do
      let locals ← decodeMap nameLess asString Pan.decodeValue localsF
      let globals ← decodeMap nameLess asString Pan.decodeValue globalsF
      let eshapes ← decodeMap nameLess asString Pan.decodeShape eshapesF
      let memaddrs ← decodeWordSet memaddrsF
      let memory ← decodeMemory memaddrs memoryF
      let shMemaddrs ← decodeWordSet shMemaddrsF
      let code ← decodeMap nameLess asString decodePanFunction codeF
      .ok ⟨locals, globals, eshapes, memaddrs, memory, shMemaddrs, ← decodeNat clockF,
        ← decodeBool beF, ← decodeWord 64 baseF, ← decodeWord 64 topF, code,
        ← decodeNat ffiF, ← (← asList eventsF).mapM decodeIOEvent⟩

inductive Vector where
  | crepEval (name : Name) (prog : Crep.Prog) (initial : CrepState)
    (result : Option CrepResult) (final : CrepState)
  | panEval (name : Name) (prog : Pan.Prog) (initial : PanState)
    (result : Option PanResult) (final : PanState)
  | panToCrep (name : Name) (panCode : List (Name × Pan.Function))
    (crepCode : List (Name × Crep.Function))
  deriving Repr

def encodeCode (encodeFunction : α → Sexp) (code : List (Name × α)) : Sexp :=
  encodeMap nameLess str encodeFunction code

def encodeVector : Vector → Sexp
  | .crepEval name prog initial result final =>
      ctor "crep-eval" [field "name" (str name), field "prog" (Crep.encodeProg prog),
        field "state" (encodeCrepState initial), field "result" (option encodeCrepResult result),
        field "final" (encodeCrepState final)]
  | .panEval name prog initial result final =>
      ctor "pan-eval" [field "name" (str name), field "prog" (Pan.encodeProg prog),
        field "state" (encodePanState initial), field "result" (option encodePanResult result),
        field "final" (encodePanState final)]
  | .panToCrep name panCode crepCode =>
      ctor "pan-to-crep" [field "name" (str name),
        field "pan-code" (encodeCode encodePanFunction panCode),
        field "crep-code" (encodeCode encodeCrepFunction crepCode)]

def decodeVector (s : Sexp) : Decode Vector := do
  let (kind, fields) ← asCtor s
  let (nameF, rest) ← takeField "name" fields
  let name ← asString nameF
  match kind with
  | "crep-eval" =>
      let (progF, rest) ← takeField "prog" rest
      let (stateF, rest) ← takeField "state" rest
      let (resultF, rest) ← takeField "result" rest
      let (finalF, rest) ← takeField "final" rest
      if !rest.isEmpty then .error "trailing crep-eval fields" else
        .ok (.crepEval name (← Crep.decodeProg progF) (← decodeCrepState stateF)
          (← decodeOption decodeCrepResult resultF) (← decodeCrepState finalF))
  | "pan-eval" =>
      let (progF, rest) ← takeField "prog" rest
      let (stateF, rest) ← takeField "state" rest
      let (resultF, rest) ← takeField "result" rest
      let (finalF, rest) ← takeField "final" rest
      if !rest.isEmpty then .error "trailing pan-eval fields" else
        .ok (.panEval name (← Pan.decodeProg progF) (← decodePanState stateF)
          (← decodeOption decodePanResult resultF) (← decodePanState finalF))
  | "pan-to-crep" =>
      let (panF, rest) ← takeField "pan-code" rest
      let (crepF, rest) ← takeField "crep-code" rest
      if !rest.isEmpty then .error "trailing pan-to-crep fields" else
        .ok (.panToCrep name (← decodeMap nameLess asString decodePanFunction panF)
          (← decodeMap nameLess asString decodeCrepFunction crepF))
  | _ => .error s!"unknown vector kind: {kind}"

end PanZk.Pancake
