import Projection

/-!
A returning reader holds its receipt. The host checks that receipt and
independent heads. It can use either the service's retry slot or a forwarded
answer as a second opening. An invalid or missing input interrupts the host.
A negative graft means two validated openings failed to renew this receipt.
The archive arm suspends until a repair is available. On restart the host
rechecks both heads, then accepts a repair only after verifying the opening.
-/

namespace ReceiptActivity
open Activity Activity.Projection

inductive Op where
  | accepted
  | fromService
  | graftRetry
  | graftForwarded
  | graft
  | retain
  | awaitRepair
  deriving DecidableEq, Repr

def retain : Program Op := .step .retain .done .refuse

def attempt (source : Op) : Program Op :=
  .step source retain (.step .awaitRepair retain .refuse)

def renew : Program Op :=
  .step .accepted
    (.step .fromService (attempt .graftRetry) (attempt .graftForwarded))
    .refuse

/-- The reader can forget who supplied a verified opening. -/
def reader : Op → Option Op
  | .fromService => none
  | .graftRetry | .graftForwarded => some .graft
  | op => some op

def endpoint := candidate reader id renew

theorem projected : project reader id renew = .ok endpoint := by rfl

theorem suspended :
    seek endpoint [(.accepted, true), (.graft, false)] =
      some (.step .awaitRepair retain .refuse) := by rfl

/-- Same accepted heads, no indication whether the current opening
helps. A local strategy would have to both retain and seek a witness. -/
def rootsOnly : Op → Option Op
  | .graftRetry | .graftForwarded => none
  | op => reader op

def obstruction : Conflict Op :=
  ⟨[(.accepted, true)], [true, false], .offer .awaitRepair, .offer .retain⟩

theorem conflict : project rootsOnly id renew = .error obstruction := by rfl

theorem roots_insufficient : ¬Uniform rootsOnly id renew :=
  project_impossible _ _ conflict

/-- A small inert table for the experiment's reader. -/
def row : Instr Op → String
  | .done => "done"
  | .refuse => "refuse"
  | .step op y n => s!"{reprStr op} {y} {n}"

def table : String :=
  let code := compile endpoint
  String.intercalate "\n" (toString code.entry :: code.rows.map row)

end ReceiptActivity

def main : IO Unit := IO.println ReceiptActivity.table
