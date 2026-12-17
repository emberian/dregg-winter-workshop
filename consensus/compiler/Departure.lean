import Exit
import Dispatch
import Message
import Lean.Data.Json

/-!
Native departure decisions for the bonded full-exit profile.

  departure paired FILE [--delay N] [--other N] [--latency N]
  departure assess NAME complete|partial|missing SLOT DEADLINE AVAILABLE OPERATOR FUND [TURNS LATENCY]
  departure check FILE

FILE is the paired.json array (or - for stdin). OPERATOR and FUND are 0/1.
The host authenticates stage, job, commitments, slot, policy and purse.
The snapshot is a diagnostic input only. The local controller still has
to atomically bind the pair, preserve the assignment and publish the
exact signed wires. Neither a quote nor a timing repair grants that right.
-/

namespace Departure
open Lean (Json toJson)

private def check (p : Bool) (why : String) : Except String Unit := do
  unless p do throw why

private def u64 (n : Nat) : Except String Nat := do
  check (n < 2^64) "u64 overflow"
  return n

private def number (s : String) : Except String Nat := do
  let some n := s.toNat? | throw "expected unsigned integer"
  check (toString n == s) "expected canonical unsigned integer"
  u64 n

private def flag : String → Except String Bool
  | "1" => .ok true
  | "0" => .ok false
  | _ => .error "expected 0 or 1"

private def validProfile (q : Exit.Request) : Except String Unit := do
  check (0 < q.turns && q.turns ≤ 36 && 0 < q.latency && q.latency ≤ 1000) "unsupported profile"
  let _ ← u64 (q.now + (q.turns + 2) * q.latency)
  let _ ← u64 (q.deadline + 2 * q.latency)

def possible (q : Exit.Request) (complete : Bool) (mode : Exit.Mode) (cash : Nat) : Bool :=
  match Exit.quote q complete mode with
  | none => false
  | some n => decide (n ≤ cash)

private theorem repeated (a : RecoveryRights.Action) (role : a.role = 0)
    (n : Nat) (p : RecoveryRights.Plan) :
    Exit.single ((List.replicate n a).foldr RecoveryRights.Plan.act p) = Exit.single p := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, Exit.single, role, ih]

theorem one_role (q : Exit.Request) (complete : Bool) (mode : Exit.Mode) :
    Exit.single (Exit.program q complete mode) = true := by
  cases mode <;> simp [Exit.program, Exit.branch, Exit.single, Exit.requireKeys, repeated]

/-- The actual decision reads the verified quote, retaining all capability
and time guards. Missing inputs cannot be repaired by cash alone. -/
theorem possible_exact (q : Exit.Request) (complete : Bool) (mode : Exit.Mode) (cash : Nat)
    (bounds : 0 < q.turns ∧ q.turns ≤ 36 ∧ 0 < q.latency ∧ q.latency ≤ 1000) :
    possible q complete mode cash = true ↔ q.fee ≤ cash ∧
      RecoveryRights.runs (Exit.program q complete mode) (Exit.context q) (Exit.funds (cash-q.fee)) := by
  rw [← Exit.quote_exact q complete mode cash bounds (one_role _ _ _)]
  unfold possible
  cases Exit.quote q complete mode <;> simp

/-- Price in isolation, without allowing a missed deadline or lost right
to erase the cash requirement. Only possible decides the live verdict. -/
def price (q : Exit.Request) (mode : Exit.Mode) : Except String Nat := do
  let probe := {q with now := 0, deadline := (q.turns + 1) * q.latency + 1,
                        stage := true, operator := true, payer := true}
  let some amount := Exit.quote probe true mode | throw "no cost quote"
  u64 amount

def cleanupEnd (now deadline latency : Nat) :=
  max (now + latency) deadline + 2 * latency

def latestStart (deadline packets latency : Nat) : Int :=
  (deadline : Int) - (packets * latency : Nat) - 1

structure Assessment where
  allowed : Bool
  pay : Bool
  missing : List String
  operator : Nat
  backup : Nat
  shortfall : Nat
  latest : Option Int
  readyBy : Nat
  steps : List String

def Assessment.json (r : Assessment) := Json.mkObj [
  ("outcome", toJson (if r.allowed then "possible" else "blocked")),
  ("obligation", toJson (if r.pay then "pay and reclaim" else "cleanup only")),
  ("missing", toJson r.missing), ("operator", toJson r.operator),
  ("backup", toJson r.backup), ("shortfall", toJson r.shortfall),
  ("latest_start", toJson r.latest), ("ready_by", toJson r.readyBy), ("steps", toJson r.steps)]

def assess (name : String) (q : Exit.Request) (complete pay : Bool)
    (available : Nat) : Except String Assessment := do
  validProfile q
  check (!name.isEmpty) "empty job name"
  let mode := if pay then Exit.Mode.pay else Exit.Mode.sweep
  let amount ← price q mode
  let finish := q.now + (q.turns + 1) * q.latency
  let mut missing := []
  if pay && !(complete && q.stage) then missing := ("complete:" ++ name) :: missing
  if pay && finish ≥ q.deadline then missing := "deadline:spend" :: missing
  if pay && q.turns > 1 && q.now + q.turns * q.latency ≥ q.deadline then
    missing := "deadline:verify" :: missing
  if !q.payer then missing := ("fund:" ++ name) :: missing
  if !q.operator then missing := ("sign:" ++ name) :: missing
  if !q.stage then missing := ("stage:" ++ name) :: missing
  let ready := if pay then max finish q.deadline + q.latency else cleanupEnd q.now q.deadline q.latency
  let steps := if pay then List.replicate (q.turns - 1) "verify" ++ ["spend"] else ["expired sweep"]
  return ⟨possible q complete mode available, pay, missing.reverse, amount - q.fee, amount,
          amount - available, if pay then some (latestStart q.deadline (q.turns+1) q.latency) else none,
          ready, steps ++ ["permissionless recall"]⟩

structure Stage where
  name : String
  commitment : String
  ready : Bool
  deadline : Nat
  debit : Nat
  maximum : Nat
  deriving Repr

structure Snapshot where
  scope : String
  cash : Nat
  floor : Nat
  now : Nat
  first : Stage
  second : Stage
  available : Nat

private def digest (j : Json) : Except String String := do
  let s ← j.getStr?
  check (s.length == 64 && s.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))
    "expected lowercase digest"
  return s

private def quantity (j : Json) : Except String Nat := do
  u64 (← j.getNat?)

private def readStage (j : Json) : Except String Stage := do
  let [name, commitment, complete, deadline, debit, maximum] := (← j.getArr?).toList
    | throw "expected six stage fields"
  return ⟨← digest name, ← digest commitment, ← complete.getBool?, ← quantity deadline,
    ← quantity debit, ← quantity maximum⟩

def readSnapshot (text : String) : Except String Snapshot := do
  let [scope,cash,floor,now,stages,available] := (← (← Json.parse text).getArr?).toList
    | throw "expected six snapshot fields"
  let [a,b] := (← stages.getArr?).toList | throw "expected two jobs"
  return ⟨← scope.getStr?, ← quantity cash, ← quantity floor, ← quantity now,
          ← readStage a, ← readStage b, ← quantity available⟩

private def digestValue (s : String) : Nat :=
  s.toList.foldl (fun n c => n*16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

private def observed (s : Stage) : Disclosure.History :=
  let bit := s.ready.toNat
  ⟨[bit], fun key => if key == 0 then 1 else if key == 1 then bit else digestValue s.commitment⟩

private def fields : List Disclosure.Field := [⟨0,1⟩, ⟨1,1⟩, ⟨2,256⟩]

/-- Field 0 is the marker, field 1 the checked stage bit, field 2 a more costly
lookup key. Neither a raw bit nor a raw digest authenticates the input. -/
def selected (a b : Stage) : Bool := Id.run do
  let hs := [observed a, observed b]
  let some fs := Disclosure.synthesize hs fields | return false
  let actions := Message.cells hs fs
  return fs == [⟨1,1⟩] && actions.lookup [0] == some 0 && actions.lookup [1] == some 1

theorem stage_projection {a b : Stage} {fs : List Disclosure.Field}
    (ok : Disclosure.synthesize [observed a,observed b] fields = some fs) :
    ∀ s ∈ [a,b], (Message.cells [observed a,observed b] fs).lookup (Disclosure.view fs (observed s))
      = some s.ready.toNat := by
  intro s mem
  have contained : observed s ∈ [observed a,observed b] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp
  obtain ⟨act, safe, hit⟩ := (Message.table_optimal ok).2.1 _ contained
  have equal : act = s.ready.toNat := by simpa [observed] using safe
  exact equal ▸ hit

structure Scenario where
  latency : Nat := 2
  delay : Nat := 0
  other : Nat := 0

structure Forecast where
  start : Nat
  latest : Int
  gap : Nat
  idle : Option Nat
  ordered : Dispatch.Report

def Forecast.slack (f : Forecast) : Int := f.latest - f.start

def Forecast.json (s : Snapshot) (p : Scenario) (f : Forecast) := Json.mkObj [
  ("slot", toJson s.now), ("modeled_start", toJson f.start),
  ("pay_by", toJson (s.second.deadline - 1)), ("latency", toJson p.latency),
  ("latest_start", toJson f.latest), ("slack", toJson f.slack),
  ("competing", toJson p.other), ("reservation_gap", toJson f.gap),
  ("reversed_split_idle", toJson f.idle), ("stage_bit", toJson "cleanup then payment"),
  ("ordered", Json.mkObj [
    ("accepted", toJson f.ordered.accepted), ("needed", toJson f.ordered.needed),
    ("extra_cash", toJson f.ordered.topup), ("extra_slots", toJson f.ordered.delay.extra),
    ("witness", toJson ((f.ordered.delay.witness.map Dispatch.Job.name).getD "-"))])]

def queue (s : Snapshot) : List Dispatch.Job :=
  [⟨s.first.name, 0, 0, s.first.debit⟩, ⟨s.second.name, 37, s.second.deadline, s.second.debit⟩]

def handoff (s : Snapshot) (p : Scenario) :=
  cleanupEnd s.now s.first.deadline p.latency + p.delay

def orderedReport (s : Snapshot) (p : Scenario) :=
  Dispatch.report (handoff s p) p.latency (s.cash - p.other) s.floor (queue s)

/-- The earlier cleanup is charged once in cash and in time. After
waiting for its sweep and recall the strict payment deadline still holds. -/
theorem ordered_exact (s : Snapshot) (p : Scenario) (debit : p.other ≤ s.cash) :
    (orderedReport s p).accepted = true ↔
      s.floor + s.first.debit + s.second.debit + p.other ≤ s.cash ∧
      handoff s p + 37 * p.latency < s.second.deadline := by
  have timed : Dispatch.timed (queue s) =
      [⟨s.second.name, 37, s.second.deadline, s.second.debit⟩] := rfl
  rw [orderedReport, Dispatch.accepted_exact, Dispatch.Ready, timed]
  simp [Dispatch.total, queue, List.perm_singleton, Dispatch.Meets, Dispatch.duration]
  omega

def cleanupRequest (s : Snapshot) (p : Scenario) : Exit.Request :=
  {now := s.now, deadline := s.first.deadline, latency := p.latency}

def paymentRequest (s : Snapshot) (p : Scenario) : Exit.Request :=
  {now := handoff s p, deadline := s.second.deadline, latency := p.latency}

def reserveMatches (s : Snapshot) (p : Scenario) : Bool :=
  p.other ≤ s.available && s.floor + s.first.maximum + s.available == s.cash

private def validate (s : Snapshot) (p : Scenario) : Except String Unit := do
  let a := s.first
  let b := s.second
  check (!s.scope.isEmpty && a.name != b.name && a.commitment != b.commitment)
    "invalid scope or duplicate job"
  check (!a.ready && b.ready) "expected partial followed by complete"
  check (selected a b) "stage projection failed"
  check (reserveMatches s p) "unexpected reservation balance"
  let q := cleanupRequest s p
  check (s.floor == q.floor) "unexpected rescue floor"
  validProfile q
  validProfile (paymentRequest s p)
  check (a.deadline > 0 && b.deadline > 0) "zero deadline"
  let maximum ← price q .reserve
  check (a.maximum == maximum && b.maximum == maximum &&
         a.debit == (← price q .sweep) && b.debit == (← price q .pay))
    "recorded debit or maximum differs from the recovery quote"

/-- Swap the two allowances, keeping demand fixed. Idle cash includes
unassigned purse slack plus each operator's unused allowance. Truncated
Nat subtraction counts only surpluses. A shortfall at the other operator
cannot spend those funds. No split exists if the purse cannot fund both. -/
def reversedIdle (capacity a b : Nat) : Option Nat :=
  if a + b ≤ capacity then some (capacity - (a + b) + (b - a) + (a - b)) else none

theorem reversed_idle_exact (capacity a b : Nat) :
    reversedIdle capacity a b =
      if a + b ≤ capacity then some (capacity - 2 * min a b) else none := by
  unfold reversedIdle
  split <;> simp only [Option.some.injEq] <;> omega

theorem split_controls :
    reversedIdle 15 3 8 = some 9 ∧ reversedIdle 15 8 3 = some 9 ∧
    reversedIdle 15 6 6 = some 3 ∧ reversedIdle 10 3 8 = none := by decide

private def candidate (s : Snapshot) (p : Scenario) : Forecast :=
  let a := s.first
  let b := s.second
  let capacity := s.cash - s.floor - p.other
  let idle := reversedIdle capacity a.debit b.debit
  ⟨handoff s p, latestStart b.deadline 37 p.latency,
   a.maximum + b.maximum - capacity, idle, orderedReport s p⟩

def live (s : Snapshot) (p : Scenario) : Bool :=
  !s.first.ready && s.second.ready && reserveMatches s p &&
  s.floor + s.first.debit + s.second.debit + p.other ≤ s.cash &&
  0 < p.latency && p.latency ≤ 1000 &&
  possible (cleanupRequest s p) false .sweep s.first.debit &&
  possible (paymentRequest s p) true .pay s.second.debit

/-- Quote observed cleanup first. The 37 timed payment packets include funding.
A late payment cannot be turned into success by a different operator assignment. -/
def forecast (s : Snapshot) (p : Scenario) : Except String Forecast :=
  match validate s p with
  | .error err => .error err
  | .ok _ =>
    let result := candidate s p
    if result.ordered.accepted && !live s p then
      .error "individual exit refused paired assignment"
    else .ok result

def fundedPath (q : Exit.Request) (complete : Bool) (mode : Exit.Mode) (cash : Nat) : Prop :=
  q.fee ≤ cash ∧ RecoveryRights.runs (Exit.program q complete mode)
    (Exit.context q) (Exit.funds (cash - q.fee))

/-- Link every positive paired report to the original guarded Exit programs.
These runs use distinct operator accounts, backed together by the same purse.
The host must actually hold these rights and implement the quoted sequencing. -/
theorem forecast_safe {s : Snapshot} {p : Scenario} {r : Forecast}
    (hit : forecast s p = .ok r) (go : r.ordered.accepted = true) :
    s.first.ready = false ∧ s.second.ready = true ∧
    s.floor + s.first.debit + s.second.debit + p.other ≤ s.cash ∧
    handoff s p + 37 * p.latency < s.second.deadline ∧
    fundedPath (cleanupRequest s p) false .sweep s.first.debit ∧
    fundedPath (paymentRequest s p) true .pay s.second.debit := by
  unfold forecast at hit
  cases valid : validate s p with
  | error e => simp [valid] at hit
  | ok u =>
    simp only [valid] at hit
    split at hit
    · contradiction
    · next safe =>
      cases hit
      have ready : live s p = true := by simpa [go] using safe
      simp only [live, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ready
      obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩, _⟩, cash⟩, lo⟩, hi⟩, clean⟩, pay⟩ := ready
      have timing := ((ordered_exact s p (by omega)).mp go).2
      exact ⟨a,b,cash,timing,
        (possible_exact (cleanupRequest s p) _ _ _ ⟨show 0 < 36 by decide, Nat.le_refl _, lo, hi⟩).mp clean,
        (possible_exact (paymentRequest s p) _ _ _ ⟨show 0 < 36 by decide, Nat.le_refl _, lo, hi⟩).mp pay⟩

private def options (p : Scenario) : List String → Except String Scenario
  | [] => .ok p
  | "--latency" :: n :: rest => do options {p with latency := ← number n} rest
  | "--delay" :: n :: rest => do options {p with delay := ← number n} rest
  | "--other" :: n :: rest => do options {p with other := ← number n} rest
  | _ => .error "expected --delay N, --other N or --latency N"

private def assessArgs (args : List String) : Except String Json := do
  let name :: stage :: slot :: deadline :: available :: op :: fund :: rest := args
    | throw "expected NAME complete|partial|missing SLOT DEADLINE AVAILABLE OPERATOR FUND [TURNS LATENCY]"
  check (["complete","partial","missing"].contains stage) "unknown stage state"
  let (turns, latency) ← match rest with
    | [] => pure (36,2)
    | [t,l] => do pure (← number t, ← number l)
    | _ => throw "unexpected assess arguments"
  let q : Exit.Request := { now := ← number slot, deadline := ← number deadline, turns, latency,
                            stage := stage != "missing", operator := ← flag op, payer := ← flag fund }
  let cash ← number available
  let pay ← assess name q (stage == "complete") true cash
  let clean ← assess name q (stage == "complete") false cash
  return .arr #[pay.json, clean.json]

private def paired (text : String) (args : List String) : Except String (UInt32 × Json) := do
  let snapshot ← readSnapshot text
  let p ← options {} args
  let result ← forecast snapshot p
  return (if result.ordered.accepted then 0 else 1, result.json snapshot p)

private def individualControls : Except String Unit := do
  let base : Exit.Request := {now := 10, deadline := 85}
  let pay ← assess "order" base true true 2078120
  let clean ← assess "order" base true false 2078120
  check (pay.allowed && pay.backup == 2078120 && pay.latest == some 10 && pay.readyBy == 87)
    "wrong payment cost or timing"
  check (clean.allowed && clean.backup == 900880 && clean.readyBy == 89)
    "wrong cleanup cost or timing"
  let late ← assess "order" {base with now := 11} true true 2078120
  check (!late.allowed && late.missing == ["deadline:spend"]) "payment at expiry passed"
  check (possible {base with now := 85} true .sweep 900880) "cleanup at expiry failed"
  for doPay in [true, false] do
    let cash := if doPay then 2078120 else 900880
    let short ← assess "order" base true doPay (cash - 1)
    check (!short.allowed && short.shortfall == 1) "one-lamport cut failed"
    for q in [{base with payer := false}, {base with operator := false}, {base with stage := false}] do
      let lost ← assess "order" q true doPay cash
      check (!lost.allowed && !lost.missing.isEmpty) "missing authority or stage passed"
  let partialPay ← assess "order" base false true 2078120
  check (!partialPay.allowed && partialPay.missing == ["complete:order"] &&
         possible base false .sweep 900880) "partial upload supplied payment"
  check (Exit.quote base false .reserve == some 2078120 &&
         Exit.quote base false .guarantee == none) "unknown cut guaranteed payment"

private def messageControls : Except String Unit := do
  let (collision, result) ← Message.run ["1", "0:1", "1:1"]
  let histories ← (← (← Json.parse result).getObjVal? "histories").getArr?
  check (collision == 1 && histories == #[toJson 0, toJson 1]) "collision did not block"
  let (status, result) ← Message.run ["1,2,9", "0,2:0,1,0", "1,2:0,1,1", "3:0,0,2"]
  let value ← Json.parse result
  let policy ← Json.parse "[{\"view\":[1],\"action\":2},{\"view\":[0],\"action\":3}]"
  check (status == 0 && (← value.getObjVal? "fields") == toJson [1] &&
         (← value.getObjVal? "cells") == policy) "lost-reply route did not bind assignment"

/-- Regression against the private two-job capture. Validate the *computed*
state and perturb each admission condition. Other snapshots use paired. -/
def controls (text : String) : Except String Json := do
  individualControls
  messageControls
  let s ← readSnapshot text
  let a := s.first
  let b := s.second
  let launch ← forecast s {}
  check (launch.ordered.accepted && launch.start == 196 && launch.latest == 219 &&
         launch.slack == 23 && launch.gap == 1177240 && launch.idle == some 1177240)
    "unexpected frozen schedule"
  let larger := {s with cash := s.cash + 17, available := s.available + 17}
  let spare ← forecast larger {}
  check (spare.idle == some 1177257 && spare.gap == 1177223 &&
         live larger {other := 17} && !live larger {other := 18} &&
         !live {larger with available := s.available} {})
    "split surplus, competing cash or stale hold incorrect"
  let edge ← forecast s {delay := 23}
  check (edge.ordered.accepted && edge.slack == 0) "last feasible handoff refused"
  let lost ← forecast s {delay := 24, other := 1}
  check (!lost.ordered.accepted && lost.ordered.topup == 1 && lost.ordered.delay.extra == 1 &&
         lost.ordered.delay.witness.map Dispatch.Job.name == some b.name && lost.idle.isNone)
    "joint timing and competing allocation control failed"
  let slow ← forecast s {latency := 3}
  check (!slow.ordered.accepted && slow.slack == -16 && slow.ordered.delay.extra == 16)
    "latency control failed"
  for wrong in [{s with available := s.available - 1},
                {s with first := b, second := a},
                {s with first := {a with debit := b.debit}, second := {b with debit := a.debit}},
                {s with first := {a with debit := a.debit - 1}},
                {s with second := {b with maximum := b.maximum + 1}},
                {s with second := {b with name := a.name}},
                {s with second := {b with commitment := a.commitment}}] do
    check (!(forecast wrong {}).isOk) "changed reservation, assignment or debit passed"
  check (!(forecast s {latency := 0}).isOk &&
         !(forecast s {other := s.available + 1}).isOk &&
         !(forecast s {delay := 2^64-1}).isOk)
    "invalid latency, capacity or overflow passed"
  return Json.mkObj [("status", toJson "ok"), ("snapshot", launch.json s {}),
    ("last", edge.json s {delay := 23}), ("short", lost.json s {delay := 24, other := 1}),
    ("slow", slow.json s {latency := 3})]

private def read (path : String) : IO String :=
  if path == "-" then do (← IO.getStdin).readToEnd else IO.FS.readFile path

def cli (args : List String) : IO (Except String (UInt32 × Json)) := do
  match args with
  | "assess" :: rest => return (assessArgs rest).map (0, ·)
  | "paired" :: path :: rest => return paired (← read path) rest
  | ["check",path] => return (controls (← read path)).map (0, ·)
  | _ => return .error "expected paired, assess or check"

end Departure

def main (args : List String) : IO UInt32 := do
  try
    match ← Departure.cli args with
    | .error err => IO.eprintln err; return 2
    | .ok (code, result) => IO.println result.compress; return code
  catch e => IO.eprintln e; return 2
