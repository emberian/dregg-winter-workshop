import RecoveryRights

/-!
Model of the holder-side budget for a common-maturity series.
The unit is a transaction gas *limit* (or other non-shareable capacity).
One holder may have to do extra work. Everyone can be first to collect.
The fee field here consumes the entire required budget for the one action.
There is no assertion that the EVM charges this full amount or that its gas
schedule is fixed. We assume the right is mature and the backing available.
-/
namespace NoonDelivery
open RecoveryRights

def claim (i limit : Nat) : Plan :=
  sequential i [⟨limit, 0, 0, 0⟩]

theorem can_claim (i limit : Nat) (c : Context) (cap : Funds) :
    runs (claim i limit) c cap ↔ limit ≤ cap i := by
  rw [compile_exact, claim, single_role]
  simp only [List.mem_singleton, exists_eq_left, ExitLiquidity.required]
  constructor
  · intro h
    simpa using h i
  · intro h j
    by_cases e : j = i
    · subst j
      simpa using h
    · simp [e]

/-- A coalition cannot insist another holder go first. It must work for
each claimant as first mover as well as for any later mover. -/
def independent (ids : List Nat) (base cap : Funds) (extra : Nat) (c : Context) :=
  ∀ i ∈ ids, ∀ j ∈ ids,
    runs (claim j (base j + if i = j then extra else 0)) c cap

theorem exact (ids : List Nat) (base cap : Funds) (extra : Nat) (c : Context) :
    independent ids base cap extra c ↔ ∀ j ∈ ids, base j + extra ≤ cap j := by
  simp only [independent, can_claim]
  constructor
  · intro h j hj
    simpa using h j hj j hj
  · intro h i _ j hj
    specialize h j hj
    split <;> omega

/-- Sum of the independently required limits, for a list of distinct holders.
The list represents positions with separate budgets, not repeated exercises
of the same capability. -/
theorem independent_cost (ids : List Nat) (base : Funds) (extra : Nat) :
    (ids.map (fun i => base i + extra)).sum = (ids.map base).sum + ids.length * extra := by
  induction ids with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]
    omega

/-- If one serialized service can fund the surcharge once, after the first
claim it is no longer required. This assumes a real common payment facility
and irrevocable consumption of the first-mover flag. -/
def fees (base : Funds) (extra : Nat) : List Nat → List Nat
  | [] => []
  | i :: is => (base i + extra) :: is.map base

theorem realized_cost (i : Nat) (is : List Nat) (base : Funds) (extra : Nat) :
    (fees base extra (i::is)).sum = ((i::is).map base).sum + extra := by
  simp only [fees, List.sum_cons, List.map_cons]
  omega

/-- Initial one-shot cost can rise while preserving the exact total payout.
Every holder budget that could exercise before can still exercise iff no
individual minimum increases. -/
theorem preserves (ids : List Nat) (old new : Funds) (c : Context) :
    (∀ cap, independent ids old cap 0 c → independent ids new cap 0 c) ↔
    ∀ i ∈ ids, new i ≤ old i := by
  simp only [exact, Nat.add_zero]
  constructor
  · intro h
    exact h old (fun _ _ => Nat.le_refl _)
  · intro h cap ho i hi
    exact Nat.le_trans (h i hi) (ho i hi)

/-- A refusal at the limits measured in noon-delivery.json. The gas
    thresholds are parameters of the recovery model, not an EVM theorem.
    All three wallets can go first on direct backing. None can absorb the
    extra work of collecting the assigned receivable under the same cap. -/
theorem refuse_deferred_collection (c : Context) :
    independent [0,1,2] (fun _ => 48178) (fun _ => 55000) 0 c ∧
    ¬ independent [0,1,2] (fun _ => 48178) (fun _ => 55000) (66056 - 48178) c ∧
    ∀ i ∈ [0,1,2], ¬ runs (claim i 66056) c (fun _ => 55000) := by
  refine ⟨(exact ..).mpr (by intros; decide), ?_, ?_⟩
  · intro ok
    have tooMuch := (exact ..).mp ok 0 (by simp)
    contradiction
  · intro i _
    rw [can_claim]
    decide

end NoonDelivery
