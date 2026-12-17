import RecoveryRights

/-! The executable fee decision uses the same compiler as compile_exact.
The single operator has role 0. The separate payer transfers the quote
and pays one fee. Its permanently protected floor is outside the allowance.
All capabilities below are local to one independently selected job. -/
namespace Exit
open RecoveryRights

def single : Plan → Bool
  | .done => true
  | .act a p => a.role == 0 && single p
  | .choose p q | .every p q => single p && single q

theorem support (p : Plan) (c : Context) (ok : single p = true)
    (r : Funds) (mem : r ∈ compile p c) (i : Nat) (ne : i ≠ 0) : r i = 0 := by
  induction p generalizing c r with
  | done => simp [compile] at mem; simp [mem]
  | act a p ih =>
    simp [single] at ok
    simp only [compile] at mem
    split at mem
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
      simpa [prepend, ok.1, ne] using ih _ ok.2 s hs
    · simp at mem
  | choose p q left right =>
    simp [single] at ok
    rcases List.mem_append.mp mem with h | h
    · exact left c ok.1 r h
    · exact right c ok.2 r h
  | every p q left right =>
    simp [single] at ok
    obtain ⟨x,hx,hmap⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hmap
    simp [join, left c ok.1 x hx, right c ok.2 y hy]

def minimum : List Funds → Option Nat
  | [] => none
  | r :: rs => some (min (r 0) ((minimum rs).getD (r 0)))

theorem minimum_exact (rs : List Funds) (b : Nat) :
    (∃ n, minimum rs = some n ∧ n ≤ b) ↔ ∃ r ∈ rs, r 0 ≤ b := by
  induction rs with
  | nil => simp [minimum]
  | cons x xs ih =>
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    rw [← ih]
    cases h : minimum xs <;> simp [minimum, h] <;> omega

/-- Reject requests with a second spending role at this boundary. -/
def required (p : Plan) (c : Context) (transferFee : Nat) : Option Nat :=
  if single p then (minimum (compile p c)).map (· + transferFee) else none

def funds (amount : Nat) : Funds := fun i => if i = 0 then amount else 0

theorem required_exact (p : Plan) (c : Context) (ok : single p = true)
    (fee available : Nat) :
    (∃ n, required p c fee = some n ∧ n ≤ available) ↔
      fee ≤ available ∧ runs p c (funds (available - fee)) := by
  rw [compile_exact]
  simp only [required, ok, ↓reduceIte]
  constructor
  · rintro ⟨n,h,le⟩
    obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r,hr,small⟩ := (minimum_exact _ (available-fee)).mp ⟨m,hm,by omega⟩
    refine ⟨by omega,r,hr,?_⟩
    intro i
    by_cases hi : i = 0
    · simpa [funds,hi] using small
    · simp [support p c ok r hr i hi]
  · rintro ⟨le,r,hr,coversAll⟩
    have small : r 0 ≤ available - fee := by simpa [funds] using coversAll 0
    obtain ⟨m,hm,hb⟩ := (minimum_exact _ _).mpr ⟨r,hr,small⟩
    exact ⟨m+fee,by simp [hm],by omega⟩

structure Request where
  now : Nat
  deadline : Nat
  turns : Nat := 36
  latency : Nat := 2
  fee : Nat := 5000
  floor : Nat := 890880
  rent : Nat := 946560
  stage : Bool := true
  operator : Bool := true
  payer : Bool := true

def signer := 1
def stage := 2
def uploaded := 3
def returned := 4
def paid := 5
def recalled := 6
def payer := 7

def context (q : Request) : Context :=
  ⟨q.now, (if q.stage then [stage] else []) ++
    (if q.operator then [signer] else []) ++ (if q.payer then [payer] else [])⟩

def requireKeys (keys : List Nat) : Action :=
  {role := 0, fee := 0, floor := 0, debit := 0, credit := 0, needs := keys}

def branch (q : Request) (complete pay demandPayment : Bool) : Plan :=
  let step := { requireKeys [signer,stage,uploaded] with
                fee := q.fee, floor := q.floor, slots := q.latency, deadline := some q.deadline }
  let reclaimStep : Action := {
    toTurn := ⟨q.fee,q.floor,0,0⟩
    role := 0
    needs := [signer,returned]
    slots := q.latency
    earliest := q.deadline
    loses := [returned]
    grants := [recalled]
  }
  let tail := Plan.act reclaimStep (.act (requireKeys (if demandPayment then [recalled,paid] else [recalled])) .done)
  let settle : Action := { step with debit := 2*q.rent, credit := 2106000, loses := [stage], grants := [paid,returned] }
  let sweep : Action := {
    toTurn := ⟨q.fee,q.floor,0,15000⟩
    role := 0
    needs := [signer,stage]
    slots := q.latency
    earliest := q.deadline
    loses := [stage]
    grants := [returned]
  }
  let work := if pay then
      (List.replicate (q.turns - 1) step).foldr Plan.act (.act settle tail)
    else .act sweep tail
  .act { requireKeys [payer] with slots := q.latency, loses := [payer], grants := if complete then [uploaded] else [] } work

inductive Mode where
  | reserve | pay | sweep | guarantee | best

def program (q : Request) (complete : Bool) : Mode → Plan
  | .pay => branch q complete true true
  | .sweep => branch q complete false false
  | .reserve => .every (branch q true true true) (branch q false false false)
  | .guarantee => .every (branch q true true true) (branch q false false true)
  | .best => .choose (branch q complete true true) (branch q complete false false)

def quote (q : Request) (complete : Bool) (m : Mode) : Option Nat :=
  if 0 < q.turns && q.turns ≤ 36 && 0 < q.latency && q.latency ≤ 1000 then
    required (program q complete m) (context q) q.fee
  else none

private theorem repeated (a : Action) (role : a.role = 0) (n : Nat) (p : Plan) :
    single ((List.replicate n a).foldr Plan.act p) = single p := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, single, role, ih]

/-- Every request compiles to a plan with the single operator role, so
the boundary in `required` never rejects an exit program. -/
theorem one_role (q : Request) (complete : Bool) (m : Mode) :
    single (program q complete m) = true := by
  cases m <;> simp [program, branch, single, requireKeys, repeated]

theorem quote_exact (q : Request) (complete : Bool) (m : Mode) (available : Nat)
    (bounds : 0 < q.turns ∧ q.turns ≤ 36 ∧ 0 < q.latency ∧ q.latency ≤ 1000) :
    (∃ n, quote q complete m = some n ∧ n ≤ available) ↔
      q.fee ≤ available ∧ runs (program q complete m) (context q) (funds (available-q.fee)) := by
  simpa [quote, bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2] using
    required_exact (program q complete m) (context q) (one_role q complete m) q.fee available

example : quote ⟨10,85,36,2,5000,890880,946560,true,true,true⟩ true .pay = some 2078120 := by decide +kernel


example : quote {now:=10,deadline:=85,stage:=false} true .pay = none := by decide +kernel
example : quote {now:=10,deadline:=85,turns:=0} true .pay = none := by decide +kernel
example : quote {now:=10,deadline:=85,operator:=false} true .sweep = none := by decide +kernel
example : quote {now:=10,deadline:=85,payer:=false} true .pay = none := by decide +kernel

end Exit
