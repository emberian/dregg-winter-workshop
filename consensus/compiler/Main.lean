import Exit
import Explain
import Disclosure
import Coordination
import Portfolio
import Coverage
import Remedy
import Live

def number (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => if n < 18446744073709551616 then .ok n else .error "u64 input required"
  | none => .error "natural input required"

def run (args : List String) : Except String String := do
  if args == ["ideas"] then
    return Disclosure.demo ++ "\n" ++ Coordination.demo ++ "\n" ++ Portfolio.demo
  if let ["personal", expected, old, current, head] := args then
    if expected != current || old != head then return "blocked changed personal premises"
    if expected.length != 64 || old.length != 64 then throw "expected two 32-byte hex identifiers"
    return "accepted personal identity and heads only"
  if args == ["live"] then
    return Coverage.demo ++ "\n" ++ Remedy.demo ++ "\n" ++ Live.demo "illustrative-request" "illustrative-head"
  let [mode,complete,now,deadline,turns,latency,cash] := args
    | throw "MODE COMPLETE NOW DEADLINE TURNS LATENCY CASH | ideas"
  let m ← match mode with
    | "pay" => pure Exit.Mode.pay | "sweep" => pure .sweep
    | "reserve" => pure .reserve | "guarantee" => pure .guarantee | "best" => pure .best
    | _ => throw "unknown mode"
  let c ← number complete
  let now ← number now
  let deadline ← number deadline
  let turns ← number turns
  let latency ← number latency
  let cash ← number cash
  if c > 1 || turns == 0 || turns > 36 || latency == 0 || latency > 1000 then throw "unsupported profile"
  let q : Exit.Request := { now,deadline,turns,latency }
  if cash < q.fee then return s!"short funding fee {q.fee}, available {cash}"
  if now + latency * (turns+2) >= 18446744073709551616 || deadline + 2*latency >= 18446744073709551616 then throw "clock bound overflow"
  let p := Exit.program q (c==1) m
  match Exit.quote q (c==1) m with
  | none => return "blocked " ++ Explain.describe p (Exit.context q) (Exit.funds (cash-q.fee))
  | some n =>
    if cash < n then return s!"short {n} " ++ Explain.describe p (Exit.context q) (Exit.funds (cash-q.fee))
    return s!"accepted {n}"

def main (args : List String) : IO UInt32 := do
  match run args with
  | .error why => IO.eprintln why; return 2
  | .ok text =>
    IO.println text
    return if args == ["ideas"] || args == ["live"] || text.startsWith "accepted " then 0 else 1
