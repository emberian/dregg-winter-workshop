import EscrowWindow
open EscrowWindow

/-- Produce a table from the executable model for the Rust wire regression.
Outcome 0 rejects admission, 1 rejects request, 2 rejects finalization,
3 refunds. The origin starts at 0. -/
def outcome (t : Terms) (r f : Nat) : Nat :=
  if !canFund t 0 then 0 else
  match step t .openEscrow (.request r) with
  | none => 1
  | some s => if (step t s (.finalize f)).isSome then 3 else 2

def main : IO Unit := do
  for grace in [0, 1, 10, 4096, maxTime] do
    for expiry in [100, maxTime - 2*grace - 2, maxTime - 2*grace - 1] do
      if expiry == 0 then continue
      let t : Terms := ⟨expiry, grace⟩
      let first := expiry + grace + 1
      -- Boundary probes coincide at zero grace and near maxTime.
      for r in [first-1, first, first+4, maxTime-grace, maxTime] |>.eraseDups do
        if r > maxTime then continue
        for f in [min maxTime (r+grace), min maxTime (r+grace+1)] |>.eraseDups do
          IO.println s!"{expiry},{grace},{r},{f},{outcome t r f}"
