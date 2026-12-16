import Disclosure

/-!
Compile an actual finite decision table from Disclosure's proven optimizer.
The receiver supplies feasible histories, safe *next* operations and costs of
authenticated fields. An observation may encode missing evidence explicitly.
An unseen answer is never permission to execute. The table proves neither
availability of a field nor correctness of a claimed action's effects.

CLI from consensus/compiler with Disclosure.olean on LEAN_PATH:
  lean --run Message.lean COSTS ACTIONS:READINGS ...
All arguments are CSV lists of nonnegative integers. A dash denotes the
empty list. Field IDs and history IDs start at zero. Cost is additive over
the chosen fixed fields. Operation IDs are scoped to the input catalog.
Example: lean --run Message.lean 1,2,9 0,2:0,1,0 1,2:0,1,1 3:0,0,2
returns field 1 alone, mapping [1] to 2 and [0] to 3. Exit 0 returns
the table. Exit 1 returns all row indices of an impossible full view.
Exit 2 means malformed input. Use at most 10 fields, 32 histories and
16 safe actions per history. The search enumerates all field subsets.
-/

namespace Message
open Disclosure

abbrev View := List Nat
abbrev Table := List (View × Nat)

def cells (hs : List History) (fs : List Field) : Table :=
  (hs.map (view fs)).eraseDups.filterMap fun v =>
    (decideAction hs fs v).map (v, ·)

theorem cell_iff (hs : List History) (fs : List Field) (v : View) (a : Nat) :
    (v,a) ∈ cells hs fs ↔ decideAction hs fs v = some a := by
  unfold cells
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w, _, hw⟩
    obtain ⟨b, hb, eq⟩ := Option.map_eq_some_iff.mp hw
    cases eq
    exact hb
  · intro ok
    refine ⟨v, List.mem_eraseDups.mpr ?_, by simp [ok]⟩
    unfold decideAction at ok
    split at ok
    · next seen =>
      obtain ⟨h, hm, answer⟩ := List.any_eq_true.mp seen
      exact List.mem_map.mpr ⟨h, hm, eq_of_beq answer⟩
    · contradiction

/-- Looking up any answer in the exported table, including one absent
from the catalog, agrees with the optimizer's decision procedure. -/
theorem lookup_exact (hs : List History) (fs : List Field) (v : View) :
    (cells hs fs).lookup v = decideAction hs fs v := by
  cases hit : (cells hs fs).lookup v with
  | some a =>
    obtain ⟨before, after_, eq, _⟩ := List.lookup_eq_some_iff.mp hit
    exact ((cell_iff hs fs v a).mp (by rw [eq]; simp)).symm
  | none =>
    cases dec : decideAction hs fs v with
    | none => rfl
    | some a =>
      have bad := List.lookup_eq_none_iff.mp hit (v,a) ((cell_iff hs fs v a).mpr dec)
      simp at bad

theorem unseen (hs : List History) (fs : List Field) (v : View)
    (miss : ∀ h ∈ hs, view fs h ≠ v) :
    (cells hs fs).lookup v = none := by
  rw [lookup_exact]
  unfold decideAction
  split
  · next hit =>
    obtain ⟨h, hm, eq⟩ := List.any_eq_true.mp hit
    exact False.elim (miss h hm (eq_of_beq eq))
  · rfl

/-- Every modeled history receives a safe action from the exported table.
A less expensive fixed subset cannot serve all histories, even by an
arbitrary decision function. -/
theorem table_optimal {hs : List History} {catalog fs : List Field}
    (hit : synthesize hs catalog = some fs) :
    fs.Sublist catalog ∧
    (∀ h ∈ hs, ∃ a ∈ h.safe, (cells hs fs).lookup (view fs h) = some a) ∧
    ∀ gs, gs.Sublist catalog → Sufficient hs gs → cost fs ≤ cost gs := by
  obtain ⟨sub, enough, least⟩ := optimal hit
  refine ⟨sub, ?_, least⟩
  intro h hm
  have known := List.all_eq_true.mp ((valid_iff hs fs).mpr enough) h hm
  cases dec : decideAction hs fs (view fs h) with
  | none => simp [dec] at known
  | some a => exact ⟨a, safe_action dec h hm rfl, (lookup_exact _ _ _).trans dec⟩

def conflict (hs : List History) (fs : List Field) : Option View :=
  (hs.find? fun h => (decideAction hs fs (view fs h)).isNone).map (view fs)

/-- When synthesis fails we can exhibit a cell of indistinguishable
histories for which even all the fields fail to identify a safe action. -/
theorem witness {hs : List History} {catalog : List Field}
    (fail : synthesize hs catalog = none) :
    ∃ v, conflict hs catalog = some v ∧
      (∃ h ∈ hs, view catalog h = v) ∧
      ¬ ∃ a, ∀ h ∈ hs, view catalog h = v → a ∈ h.safe := by
  unfold conflict
  cases found : hs.find? (fun h => (decideAction hs catalog (view catalog h)).isNone) with
  | none =>
    have enough : valid hs catalog = true := by
      apply List.all_eq_true.mpr
      intro h hm
      have ok := List.find?_eq_none.mp found h hm
      cases dec : decideAction hs catalog (view catalog h) with
      | none => simp [dec] at ok
      | some => rfl
    exact False.elim (impossible fail catalog (List.Sublist.refl _) ((valid_iff _ _).mp enough))
  | some h =>
    have hm := List.mem_of_find?_eq_some found
    have miss := List.find?_some found
    refine ⟨view catalog h, rfl, ⟨h, hm, rfl⟩, blocked hm ?_⟩
    simpa using miss

theorem triple_table :
    synthesize triple [] = none ∧ conflict triple [] = some [] ∧
    synthesize triple [bitField] = some [bitField] ∧
    cells triple [bitField] = [([0], 1), ([1], 0)] ∧
    (cells triple [bitField]).lookup [2] = none := by decide

/- The pending wire and its independently pinned assignment survived.
   The host may submit the wire before commitment (0), accept a checked
   receipt after commitment (1), or reconcile the identical wire in
   either state (2). A mismatched assignment requires refusal (3).
   Refusing all work would break the recovery obligation in the first
   two states. Fields are reply arrival, assignment match and full
   state. Costs are illustrative, not measured network bytes. -/
private def funding : List History :=
  [⟨[0,2], fun k => if k == 1 then 1 else 0⟩,
   ⟨[1,2], fun k => if k == 0 then 0 else 1⟩,
   ⟨[3], fun k => if k == 2 then 2 else 0⟩]

theorem funding_control :
    synthesize (funding.take 2) [] = some [] ∧
    cells (funding.take 2) [] = [([],2)] ∧
    synthesize funding [⟨0,1⟩] = none ∧
    synthesize funding [⟨0,1⟩, ⟨1,2⟩, ⟨2,9⟩] = some [⟨1,2⟩] ∧
    cells funding [⟨1,2⟩] = [([1],2), ([0],3)] := by decide

def rowsFor (hs : List History) (fs : List Field) (v : View) : List Nat :=
  (hs.zipIdx.filter fun pair => view fs pair.1 == v).map Prod.snd

theorem rows_exact (hs : List History) (fs : List Field) (v : View) (i : Nat) :
    i ∈ rowsFor hs fs v ↔ ∃ hit : i < hs.length, view fs hs[i] = v := by
  unfold rowsFor
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨h,j⟩, member, rfl⟩
    obtain ⟨mem, agrees⟩ := List.mem_filter.mp member
    obtain ⟨_, bound, eq⟩ := List.mem_zipIdx mem
    simp at bound eq agrees
    exact ⟨bound, eq ▸ agrees⟩
  · rintro ⟨bound, agrees⟩
    have mem := List.getElem_mem (l := hs.zipIdx) (n := i) (by simpa using bound)
    rw [List.getElem_zipIdx] at mem
    simp only [Nat.zero_add] at mem
    exact ⟨(hs[i],i), List.mem_filter.mpr ⟨mem, by simpa using agrees⟩, rfl⟩

private def numbers (s : String) : Except String (List Nat) := do
  if s == "-" then return []
  (s.splitOn ",").mapM fun word => do
    let some n := word.toNat? | throw "expected CSV of decimal natural numbers or -"
    return n

private def parseRow (width : Nat) (s : String) : Except String History := do
  let [left, right] := s.splitOn ":" | throw "expected ACTIONS:READINGS"
  let safe ← numbers left
  if safe.length > 16 then throw "at most 16 actions per row"
  let readings ← numbers right
  if readings.length != width then throw "one reading required for each field"
  -- Keys can only come from the width-checked catalog below.
  return ⟨safe, fun k => readings[k]?.getD 0⟩

private def renderCell (p : View × Nat) : String :=
  "{\"view\":" ++ toString p.1 ++ ",\"action\":" ++ toString p.2 ++ "}"

def run (args : List String) : Except String (UInt32 × String) := do
  let head :: rows := args | throw "expected COSTS ACTIONS:READINGS ..."
  if rows.isEmpty || rows.length > 32 then throw "expected 1 to 32 histories"
  let prices ← numbers head
  if prices.length > 10 then throw "at most 10 fields"
  let catalog := prices.mapIdx fun i n => Field.mk i n
  let hs ← rows.mapM (parseRow prices.length)
  match synthesize hs catalog with
  | none =>
    let some v := conflict hs catalog | throw "missing conflict witness"
    return (1, "{\"status\":\"impossible\",\"view\":" ++ toString v ++
      ",\"histories\":" ++ toString (rowsFor hs catalog v) ++ "}")
  | some fs =>
    let body := String.intercalate "," ((cells hs fs).map renderCell)
    return (0, "{\"status\":\"ok\",\"cost\":" ++ toString (cost fs) ++
      ",\"fields\":" ++ toString (fs.map Field.key) ++ ",\"cells\":[" ++ body ++ "]}")

end Message

def main (args : List String) : IO UInt32 := do
  match Message.run args with
  | .error why => IO.eprintln why; return 2
  | .ok (code, result) => IO.println result; return code
