import Exit
import Explain
import Remedy

/-!
Native controls for the recovery compiler. Compare the backwards compiler
against the existing forward interpreter and replay the returned failure
trees. Exercise the public executables separately, including their parsers,
exit statuses and reported one-lamport boundaries. All data are local.

After building the recovery and dispatch executables, invoke the compiled
regression binary with their two paths, in that order. The finite controls
are additional checks on the implementation, not a bound on Plan size.
-/
namespace Regression
open RecoveryRights

/-- An executable finite support for a plan's cash requirements.
Repeated roles need not be deduplicated to check coverage. -/
def roles : Plan → List Nat
  | .done => []
  | .act a p => a.role :: roles p
  | .choose p q | .every p q => roles p ++ roles q

theorem outside (p : Plan) (c : Context) (r : Funds) (i : Nat)
    (member : r ∈ compile p c) (unused : i ∉ roles p) : r i = 0 := by
  induction p generalizing c r with
  | done =>
    simp [compile] at member
    simp [member]
  | act a p ih =>
    simp only [roles, List.mem_cons, not_or] at unused
    simp only [compile] at member
    split at member
    · obtain ⟨s, h, rfl⟩ := List.mem_map.mp member
      simpa [prepend, unused.1] using ih _ _ h unused.2
    · simp at member
  | choose p q left right =>
    simp only [roles, List.mem_append, not_or] at unused
    rcases List.mem_append.mp member with h | h
    · exact left _ _ h unused.1
    · exact right _ _ h unused.2
  | every p q left right =>
    simp only [roles, List.mem_append, not_or] at unused
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp member
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    simp [join, left _ _ hx unused.1, right _ _ hy unused.2]

def fits (p : Plan) (c : Context) (b : Funds) : Bool :=
  (compile p c).any fun need => (roles p).all fun i => decide (need i ≤ b i)

theorem fits_exact (p : Plan) (c : Context) (b : Funds) :
    fits p c b = true ↔ runs p c b := by
  rw [compile_exact]
  simp only [fits, List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, fun i => ?_⟩
    by_cases hi : i ∈ roles p
    · exact h i hi
    · simp [outside _ _ _ _ hr hi]
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, fun i _ => h i⟩

private def require (b : Bool) (what : String) : IO Unit :=
  unless b do throw (IO.userError what)

private def compareRun (p : Plan) (c : Context) (b : Funds) (label : String) : IO Bool := do
  let expected := Remedy.feasible p c b
  require (fits p c b == expected) s!"compiler disagreement at {label}"
  match Explain.explain p c b with
  | none => require expected s!"no explanation at {label}"
  | some f => require (!expected && Explain.check p c b f) s!"wrong explanation at {label}"
  return expected

private def verify (p : Plan) (c : Context) (b : Funds) (expected : Bool) (label : String) : IO Unit := do
  require ((← compareRun p c b label) == expected) s!"execution disagreement at {label}"

/-- All 32² pairs of actions for two independent balances 0 through 9. -/
private def differential : IO Unit := do
  let mut alphabet : Array Action := #[]
  for role in [0,1] do
    for fee in [0,1] do
      for floor in [0,2] do
        for debit in [0,3] do
          for credit in [0,4] do
            alphabet := alphabet.push { role, fee, floor, debit, credit }
  let c : Context := ⟨0,[]⟩
  let mut count := 0
  for x in alphabet do
    for y in alphabet do
      let p := Plan.act x (.act y .done)
      for i in [:10] do
        for j in [:10] do
          let b := Remedy.funds [i,j]
          discard <| compareRun p c b s!"pair {count}"
          count := count + 1
  require (count == 102400) "wrong differential coverage"
  IO.println s!"{count} two-role cases agree across compile, forward execution and checked failures"

private def alternatives : IO Unit := do
  let c := Context.mk 0 [1,2]
  let dropKey := fun (n : Nat) (p : Plan) => Plan.act {Exit.requireKeys [] with loses := [n]} p
  let a := Plan.act {Exit.requireKeys [1] with fee := 3} .done
  let b := Plan.act {Exit.requireKeys [2] with fee := 7, role := 1} .done
  let cut := fun (p : Plan) => Plan.every (dropKey 1 p) (dropKey 2 p)
  let later := cut (.choose a b)
  let earlier := Plan.choose (dropKey 1 later) (dropKey 2 later)
  verify earlier c (Remedy.funds [100,100]) false "discard before observing failure"
  verify later c (Remedy.funds [3,7]) true "choose after observing failure"
  verify later c (Remedy.funds [3,6]) false "one role short"
  let debit := fun (amount : Nat) => {Exit.requireKeys [] with debit := amount}
  let first := Plan.act (debit 8) .done
  let second := Plan.act (debit 3) .done
  verify (.every first second) c (Exit.funds 8) true "exclusive alternatives"
  verify (.act (debit 8) second) c (Exit.funds 8) false "both obligations"
  verify (.act (debit 8) second) c (Exit.funds 11) true "both funded"
  verify (.act {Exit.requireKeys [] with role := 1, credit := 11} (.act (debit 8) second))
    c (Remedy.funds [0,11]) false "wrong purse"
  let submit := {Exit.requireKeys [1] with fee := 2, loses := [1], grants := [3]}
  let recover := Plan.act (Exit.requireKeys [3]) .done
  verify (.act submit (.choose recover (.act submit .done))) c (Exit.funds 2) true "lost response"
  verify (.act submit (.act submit .done)) c (Exit.funds 100) false "duplicate submit"
  verify (.act submit (dropKey 3 recover)) c (Exit.funds 2) false "lost receipt"
  let timed := {Exit.requireKeys [1] with earliest := 50, slots := 3, deadline := some 54}
  verify (.act timed .done) ⟨49,[1]⟩ (Exit.funds 0) true "wait then pay"
  verify (.act timed .done) ⟨51,[1]⟩ (Exit.funds 0) false "exact deadline"
  verify (.act timed (.act {Exit.requireKeys [] with grants := [1]} .done))
    ⟨49,[]⟩ (Exit.funds 0) false "late grant"
  verify (.act {Exit.requireKeys [] with grants := [1], loses := [1]} .done)
    c (Exit.funds 0) false "simultaneous loss and grant"
  IO.println "observable choices, independent purses, receipt loss and authority controls passed"

/-- Evidence is duplicable but spending its associated right is linear.
The consumer authenticates the abstract labels. Grant = 1, expected
record = 2, unrelated record = 3. -/
theorem evidence_and_authority (b : Funds) (enough : 1 ≤ b 0) :
    let settle := {Exit.requireKeys [1,2] with fee := 1, loses := [1]}
    let once := Plan.act settle .done
    runs once ⟨0,[1,2,2]⟩ b ∧
    ¬runs once ⟨0,[2,2]⟩ b ∧
    ¬runs once ⟨0,[1,3]⟩ b ∧
    ¬runs once ⟨0,[1]⟩ b ∧
    ¬runs (.act settle once) ⟨0,[1,2,2]⟩ b := by
  simp [runs, Exit.requireKeys, Action.allowed, Action.next, affordable, enough]

/-- Real legacy withdrawal and two-operator handoff profiles. -/
private def wallet : IO Unit := do
  let feeOnly := ExitLiquidity.crank 5000 890880
  let spend := ExitLiquidity.Turn.mk 5000 890880 1893120 2106000
  let init := ExitLiquidity.Turn.mk 5000 890880 25000 0
  let writer := sequential 0 (init :: List.replicate 80 feeOnly)
  let close := fun n => sequential 1 (List.replicate n feeOnly ++ [spend])
  let empty := Context.mk 0 []
  let [w] := compile writer empty | throw (IO.userError "writer alternatives")
  let [c] := compile (close 29) empty | throw (IO.userError "closer alternatives")
  require (w 0 == 1320880 && c 1 == 2043120) "actual service cash"
  verify writer empty (Exit.funds (w 0 - 1)) false "writer short"
  verify (close 29) empty (Remedy.funds [0,c 1 - 1]) false "closer short"
  for prior in [1:30] do
    let retired := {Exit.requireKeys [] with loses := [7]}
    let act := fun (t : ExitLiquidity.Turn) (p : Plan) =>
      Plan.act { toTurn := t, role := 0, needs := [7] } p
    let split := (List.replicate prior feeOnly).foldr act
      (.act retired (close (29-prior)))
    let start := Context.mk 0 [7]
    let [need] := compile split start | throw (IO.userError s!"handoff at {prior}")
    require (need 0 + need 1 == c 1 + 890880) "departed signer floor"
    verify split start need true "handoff boundary"
    verify split start (Remedy.funds [need 0, need 1 - 1]) false "replacement short"
    if prior == 15 then
      require (need 0 == 965880 && need 1 == 1968120) "recorded handoff"
  for (fee, expected) in [(5000,895880), (15000,905880), (20000,915880)] do
    let sweep : Action := {
      role := 0, fee, floor := 890880, debit := 0, credit := 15000
      earliest := 100, grants := [9] }
    let reclaim : Action := {
      role := 0, fee, floor := 890880, debit := 0, credit := 0, needs := [9] }
    let p := Plan.act sweep (.act reclaim .done)
    let ctx := Context.mk 99 []
    require ((sweep.next ctx).slot == 100) "sweep clock"
    verify p ctx (Exit.funds expected) true "sweep exact"
    verify p ctx (Exit.funds (expected-1)) false "sweep short"
  IO.println "Agave writer, 29 handoffs and sweep reward boundaries passed"

/-- Minimize by executing forward, without inspecting the output of
the backwards compiler. The ceiling covers every accepted test profile. -/
private def forwardMinimum (p : Plan) (q : Exit.Request) : Option Nat := Id.run do
  let accepts := fun n => Remedy.feasible p (Exit.context q) (Exit.funds (n-q.fee))
  let mut lo := q.fee
  let mut hi := 5000000
  if !accepts hi then return none
  for _ in [:24] do
    if lo == hi then break
    let mid := (lo + hi) / 2
    if accepts mid then hi := mid else lo := mid+1
  return some lo

private def cli (bin : String) (args : List String) (code : UInt32)
    (fragment : String) (exactLine := false) : IO Unit := do
  let got ← IO.Process.output { cmd := bin, args := args.toArray }
  let text := if code == 2 then got.stderr else got.stdout
  let matched := if exactLine then text == fragment ++ "\n" else text.contains fragment
  require (got.exitCode == code && matched)
    s!"{bin} {args}: wanted {code} / {fragment}, got {got.exitCode} / {got.stdout} {got.stderr}"

private def grid (bin : String) : IO Unit := do
  let mut count := 0
  let mut hits := 0
  let modes : List (String × Exit.Mode) :=
    [("pay",.pay), ("sweep",.sweep), ("reserve",.reserve), ("guarantee",.guarantee)]
  for (name,mode) in modes do
    for complete in [false,true] do
      for now in [0,10,11,85] do
        for deadline in [12,85] do
          for turns in [1,36] do
            for latency in [1,2] do
              let q : Exit.Request := {now, deadline, turns, latency}
              let p := Exit.program q complete mode
              let expected := forwardMinimum p q
              let args := [name, if complete then "1" else "0", toString now,
                toString deadline, toString turns, toString latency]
              require (expected == Exit.quote q complete mode) s!"threshold disagreement {args}"
              match expected with
              | none => cli bin (args ++ ["5000000"]) 1 "blocked "
              | some n =>
                verify p (Exit.context q) (Exit.funds (n-q.fee)) true "quote threshold"
                verify p (Exit.context q) (Exit.funds (n-q.fee-1)) false "one short"
                cli bin (args ++ [toString n]) 0 s!"accepted {n}" true
                cli bin (args ++ [toString (n-1)]) 1 s!"short {n} "
                hits := hits + 1
              count := count + 1
  require (count == 256 && hits == 103) "quote grid coverage"
  IO.println s!"{count} executable exit decisions passed, {hits} positive and one-lamport controls"

private def controls (bin : String) : IO Unit := do
  cli bin ["pay","1","10","85","36","2","4999"] 1 "short funding fee"
  cli bin ["pay","1","10","85","0","2","5000000"] 2 "unsupported profile"
  cli bin ["pay","1","10","85","37","2","5000000"] 2 "unsupported profile"
  cli bin ["pay","1","-1","85","36","2","5000000"] 2 "natural input required"
  let top := toString (2^64 - 1 : Nat)
  cli bin ["pay","1",top,top,"36","2","5000000"] 2 "clock bound overflow"
  cli bin ["best","0","10","85","36","2","900880"] 0 "accepted 900880" true
  cli bin ["guarantee","1","10","85","36","2","5000000"] 1 "missing IDs [5]"
  cli bin ["ideas"] 0 "Three histories, one bit"
  let digest := fun c => String.ofList (List.replicate 64 c)
  let scope := digest 'a'
  let headId := digest 'b'
  cli bin ["personal",scope,headId,scope,headId] 0 "accepted personal"
  cli bin ["personal",scope,headId,digest 'c',headId] 1 "blocked"
  cli bin ["personal",scope,headId,scope,digest 'd'] 1 "blocked"

  let fields := [scope,headId,digest 'c',digest 'd']
  let packet := fun grant evidence available valid =>
    fields ++ fields ++ [grant, evidence, available] ++ fields ++ [valid]
  let flags := ["0","1"]
  for grant in flags do
    for evidence in flags do
      for available in flags do
        for valid in flags do
          let args := "finish" :: packet grant evidence available valid
          if grant != "1" || evidence != "1" || (available == "1" && valid != "1") then
            cli bin args 1 "blocked"
          else if available == "0" then
            cli bin args 0 s!"request-reply {digest 'd'}" true
          else
            cli bin args 0 s!"propose-finish {headId} {digest 'd'}" true
  let ok := packet "1" "1" "1" "1"
  for offset in [4,11] do
    for pos in [:4] do
      let args := "finish" :: ok.set (offset+pos) (digest 'e')
      cli bin args 1 (if offset == 4 then "blocked" else "replyBinding")
  for bad in [ok.set 0 (String.ofList (List.replicate 63 'a')), ok.set 0 (digest 'A')] do
    cli bin ("finish" :: bad) 2 "canonical digest"
  for bad in [ok.set 8 "true", ok.set 15 "2"] do
    cli bin ("finish" :: bad) 2 "boolean required"
  IO.println "CLI limits, personal IDs, 16 finish branches, 8 substitutions and 4 malformed replies passed"

/-- A solvent pair can miss the cutoff. A sweep consumes cash but no
pre-expiry scheduling time. Only the external authority sets deadlines. -/
private def queue (bin : String) : IO Unit := do
  let checkQueue := fun cash jobs code report =>
    cli bin (["10","2",cash,"890880"] ++ jobs) code report true
  let first := "alpha:37:85:2078120"
  let second := "beta:37:85:2078120"
  let sweep := "cleanup:0:0:900880"
  checkQueue "2969000" [first] 0 "accepted 2969000 0 0 -"
  checkQueue "3869880" [first,second] 1 "blocked 5047120 1177240 74 beta"
  checkQueue "5047120" [first,second] 1 "blocked 5047120 0 74 beta"
  checkQueue "5047120" ["beta:37:159:2078120",first] 0 "accepted 5047120 0 0 -"
  checkQueue "5047120" [first,"beta:37:158:2078120"] 1 "blocked 5047120 0 1 beta"
  checkQueue "3869880" [sweep,first] 0 "accepted 3869880 0 0 -"
  checkQueue "3869879" [sweep,first] 1 "blocked 3869880 1 0 -"
  cli bin ["10","2","5047120","890880",first,first] 2 "duplicate job"
  cli bin ["10","2","5047120","890880","miss:0:1:1"] 2 "zero packets"
  IO.println "cash and time contention, cleanup, parser and retry identity checks passed"

def run (recovery dispatch : String) : IO Unit := do
  differential
  alternatives
  wallet
  grid recovery
  controls recovery
  queue dispatch

end Regression

def main (args : List String) : IO Unit := do
  let [recovery, dispatch] := args
    | throw (IO.userError "usage: regression PATH_TO_RECOVERY PATH_TO_DISPATCH")
  Regression.run recovery dispatch
