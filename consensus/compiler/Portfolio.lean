import RecoveryRights

/-!
Underwrite one dedicated backup purse. Each scenario lists the jobs that
must be served together, including any cleanup liabilities. The backup can
select these transfers after observing the scenario. Once transferred, the
funds never come back to this purse. Reserve above its own rent floor.

Jobs and their exclusive rights have canonical, externally checked identities.
A scenario consumes each at most once. Two scenarios may reuse the same right.
This model makes no independence assumption. In particular, omitting a joint
failure requires a protocol reason. A small sample of past outcomes does not
supply that reason.
-/
namespace Portfolio

structure Claim where
  job : Nat
  right : Nat
  charge : Nat
  deriving Repr, DecidableEq

abbrev Scenario := List Claim

/-- Run all transfers against one balance and consume the corresponding rights. -/
def honors : List Nat → List Nat → Nat → Scenario → Prop
  | _, _, _, [] => True
  | rights, used, cash, q :: rest =>
    q.job ∉ used ∧ q.right ∈ rights ∧ q.charge ≤ cash ∧
    honors (rights.filter (· != q.right)) (q.job :: used) (cash - q.charge) rest

def authorized : List Nat → List Nat → Scenario → Bool
  | _, _, [] => true
  | rights, used, q :: rest =>
    !used.contains q.job && rights.contains q.right &&
    authorized (rights.filter (· != q.right)) (q.job :: used) rest

def demand (s : Scenario) : Nat := (s.map Claim.charge).sum

theorem honors_iff (s : Scenario) (rights used : List Nat) (cash : Nat) :
    honors rights used cash s ↔ authorized rights used s = true ∧ demand s ≤ cash := by
  induction s generalizing rights used cash with
  | nil => simp [honors, authorized, demand]
  | cons q rest ih =>
    have step : demand (q :: rest) = q.charge + demand rest := by simp [demand]
    rw [honors, authorized, step, ih]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      List.contains_iff_mem]
    constructor
    · rintro ⟨fresh, has, paid, tail, enough⟩
      exact ⟨⟨⟨by simpa using fresh, has⟩, tail⟩, by omega⟩
    · rintro ⟨⟨⟨fresh, has⟩, tail⟩, enough⟩
      exact ⟨by simpa using fresh, has, by omega, tail, by omega⟩

def peak : List Scenario → Nat
  | [] => 0
  | s :: rest => max (demand s) (peak rest)

def reserve (rights : List Nat) (cases : List Scenario) : Option Nat :=
  if cases.isEmpty || !cases.all (authorized rights []) then none else some (peak cases)

def Covered (rights : List Nat) (cases : List Scenario) (cash : Nat) : Prop :=
  cases ≠ [] ∧ ∀ s ∈ cases, honors rights [] cash s

theorem peak_le (cases : List Scenario) (cash : Nat) :
    peak cases ≤ cash ↔ ∀ s ∈ cases, demand s ≤ cash := by
  induction cases with
  | nil => simp [peak]
  | cons s rest ih => simp [peak, Nat.max_le, ih]

/-- No quote means that no amount covers this specification. Otherwise
the quote is the exact threshold for joint service, not an expected cost. -/
theorem reserve_exact (rights : List Nat) (cases : List Scenario) (cash : Nat) :
    Covered rights cases cash ↔ ∃ q, reserve rights cases = some q ∧ q ≤ cash := by
  have valid : (cases.isEmpty || !cases.all (authorized rights [])) = false ↔
      cases ≠ [] ∧ ∀ s ∈ cases, authorized rights [] s = true := by
    simp
  unfold Covered reserve
  simp only [honors_iff]
  constructor
  · rintro ⟨hne, h⟩
    have good := valid.mpr ⟨hne, fun s hs => (h s hs).1⟩
    rw [good]
    exact ⟨peak cases, rfl, (peak_le cases cash).mpr (fun s hs => (h s hs).2)⟩
  · rintro ⟨q, eq, le⟩
    split at eq
    · contradiction
    next rejected =>
      obtain ⟨hne, ok⟩ := valid.mp (Bool.eq_false_iff.mpr rejected)
      cases eq
      exact ⟨hne, fun s hs => ⟨ok s hs, (peak_le cases cash).mp le s hs⟩⟩

theorem sharp {rights : List Nat} {cases : List Scenario} {q : Nat}
    (result : reserve rights cases = some q) (positive : 0 < q) :
    Covered rights cases q ∧ ¬Covered rights cases (q - 1) := by
  rw [reserve_exact, reserve_exact]
  constructor
  · exact ⟨q,result,Nat.le_refl _⟩
  · rintro ⟨n,hn,le⟩
    have : n = q := Option.some.inj (hn.symm.trans result)
    omega

/-- Adding a possible failure never makes an underfunded portfolio safe. -/
theorem restrict {rights : List Nat} {small large : List Scenario} {cash : Nat}
    (live : Covered rights large cash) (hne : small ≠ []) (incl : small ⊆ large) :
    Covered rights small cash :=
  ⟨hne, fun s hs => live.2 s (incl hs)⟩

/-- A quote computed on fewer scenarios never exceeds the quote for more.
A price taken from observed outcomes is a lower bound, never a reserve. -/
theorem reserve_mono {rights : List Nat} {small large : List Scenario} {q : Nat}
    (result : reserve rights large = some q) (hne : small ≠ []) (incl : small ⊆ large) :
    ∃ p, reserve rights small = some p ∧ p ≤ q :=
  (reserve_exact rights small q).mp
    (restrict ((reserve_exact rights large q).mpr ⟨q, result, Nat.le_refl _⟩) hne incl)

/-- Charge this purse for one funding transaction and enough to operate
the receiver's fresh key. Only the operator benefits from incoming credits. -/
def fund (job right fee : Nat) (ts : List ExitLiquidity.Turn) : Claim :=
  ⟨job, right, fee + ExitLiquidity.required ts⟩

theorem fund_exact (job right fee cash : Nat) (ts : List ExitLiquidity.Turn) :
    (fund job right fee ts).charge ≤ cash ↔
      ∃ sent, fee + sent ≤ cash ∧ ExitLiquidity.feasible ts sent := by
  simp only [fund, ExitLiquidity.exact_budget]
  constructor
  · intro h
    exact ⟨_, h, Nat.le_refl _⟩
  · rintro ⟨sent, h, le⟩
    omega

/-! The two jobs from docs/notes/recovery-compiler.md. Thirty-five
verification cranks plus an atomic spend bound the thirty measured turns.
Both outcomes include a separate permissionless reserve recall. -/
def recallCost := ExitLiquidity.crank 5000 890880

def cleanup (job right : Nat) : Claim :=
  fund job right 5000 [⟨5000, 890880, 0, 15000⟩, recallCost]

def payment (job right : Nat) : Claim :=
  fund job right 5000 (List.replicate 35 recallCost ++
    [⟨5000, 890880, 2 * 946560, 2106000⟩, recallCost])

def rights := [101, 102]
def observed : List Scenario := [[cleanup 1 101, payment 2 102]]
def eitherOnePays : List Scenario :=
  observed ++ [[payment 1 101, cleanup 2 102], [cleanup 1 101, cleanup 2 102]]
def bothMayPay : List Scenario :=
  eitherOnePays ++ [[payment 1 101, payment 2 102]]

example : reserve rights observed = some 2979000 := by decide +kernel
example : reserve rights eitherOnePays = some 2979000 := by decide +kernel

/-- A tempting historical price would leave the simultaneous case uncovered. -/
example : reserve rights bothMayPay = some 4156240 ∧ ¬Covered rights bothMayPay 2979000 := by
  have robust : reserve rights bothMayPay = some 4156240 := by decide +kernel
  exact ⟨robust, by simp [reserve_exact, robust]⟩

example (cash : Nat) :
    ¬Covered rights [[payment 1 101, payment 2 101]] cash := by
  have rejected : reserve rights [[payment 1 101, payment 2 101]] = none := by decide +kernel
  simp [reserve_exact, rejected]

def demo : String :=
  s!"observed {repr (reserve rights observed)}, at most one payment {repr (reserve rights eitherOnePays)}, both possible {repr (reserve rights bothMayPay)}"

end Portfolio
