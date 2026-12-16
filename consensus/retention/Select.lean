import Retention

/- One argument for required IDs followed by one per offered bundle.
The catalog owner keeps the bytes and supplies their verified coverage. -/
def numbers (s : String) : Except String (List Nat) :=
  (s.splitOn ",").mapM fun t => match t.toNat? with
    | some n => .ok n
    | none => .error "expected a natural number"

def choose (args : List String) : Except String String := do
  let req :: rows := args | throw "missing obligations"
  let required ← numbers req
  let mut entries : List Retention.Candidate := []
  for row in rows, id in [0:rows.length] do
    let bytes :: covered ← numbers row | throw "missing cost"
    entries := ⟨id, bytes, covered⟩ :: entries
  match Retention.select required entries.reverse with
  | none => return "hold"
  | some c => return s!"keep {c.id} {c.bytes}"

def main (args : List String) : IO UInt32 := do
  match choose args with
  | .ok result => IO.println result; return 0
  | .error why => IO.eprintln why; return 2
