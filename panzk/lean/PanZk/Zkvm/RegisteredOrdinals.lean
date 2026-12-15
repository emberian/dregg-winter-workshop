import PanZk.Zkvm.FpRaggedCore

/-! Registered predecessor powers for a *fixed, separately registered* book.
The input file is compiler configuration. Nothing in the arena supplies
an exponent, a run's query count or the expected trace shape. -/
namespace PanZk.Zkvm.RegisteredOrdinals
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmQueryPhase
set_option autoImplicit false

structure Run where
  tag : Nat
  sends : Nat
  products : Nat
  claims : Nat
  checks : Nat
  start : Nat
  cross : Nat
  squeeze : Nat

def Run.slots (r : Run) := max 1 (r.sends + 3 * r.products)
def Run.queries (r : Run) := r.checks + 2 * r.products

structure Plan where
  bits : Nat
  uniform : Nat
  params : Nat
  stmt : Nat
  batch : Nat
  binding : List Nat
  runs : List Run

def Plan.slots (p : Plan) := (p.runs.map Run.slots).sum
def Plan.claims (p : Plan) := (p.runs.map Run.claims).sum
def Plan.exponent (p : Plan) := (p.runs.map Run.queries).sum

private def parseRun : List Nat → Option Run
  | [tag, s, p, c, q, a, b, i] => some ⟨tag, s, p, c, q, a, b, i⟩
  | _ => none

/-- Sanity checks against accidental truncation or a mismatched file.
The native verifier remains responsible for generating the pin. -/
def parse (s : String) : Option Plan := do
  let rows ← (s.trimAscii.toString.splitOn "\n").mapM fun line =>
    (line.trimAscii.toString.splitOn " ").mapM String.toNat?
  let [bits, u, a, stmt, batch] :: binding :: rest := rows | none
  let runs ← rest.mapM parseRun
  let p : Plan := ⟨bits, u, a, stmt, batch, binding, runs⟩
  let first ← runs.head?
  let last ← runs.getLast?
  guard (first.tag == 0 && last.tag == 9 && last.products > 0)
  guard (0 < bits && bits ≤ 64 && a < u && u < stmt && stmt < batch)
  guard (binding.length ≥ 12 && binding.all (· < 2^64))
  guard (p.slots + 2*bits < 2^32 && p.claims < 2^32 && batch < 2^32)
  for (r, stop) in runs.zip ((runs.drop 1).map Run.start ++ [batch]) do
    guard (r.tag ≤ 9 && r.start < stop && r.squeeze < 2^32)
    if r.products > 0 then
      guard (r.start < r.cross && r.cross + 10*r.products == stop)
    else
      guard (r.cross == 0 && r.squeeze == 0)
  return p

private def word (n : Nat) : SP Nat := SP.const (BitVec.ofNat 64 n)

private def checkWords (en : Nat) (got expected : List Nat) : SP Unit := do
  if got.length != expected.length then SP.trapIf en
  SP.trapIf (← SP.and en (← neqWords got (← expected.mapM word)))

/-- Generate the addition chain statically, including at λ = 0. -/
private def power (l n : Nat) : SP Nat := do
  let mut v ← SP.extConst 1
  for i in (List.range (n.log2 + 1)).reverse do
    v ← SP.extMul v v
    if n.testBit i then v ← SP.extMul v l
  return v

/-- For a sequential predecessor beginning at transcript offset zero.
Use the enclosing verifier's own absorbed-word origin, coprocessor table,
packed bank and transcript λ. As in FpPcs.checkTail, coeff is in cells.
The 15 variable statement words are the enclosing verifier's obligation. -/
def check (p : Plan) (en absorbed cops stmt stmtLen uniform start bits count nCops
    nClaims coeff l : Nat) : SP Unit := do
  checkWords en [bits, count, nCops, nClaims, start, stmt, stmtLen, uniform]
    [p.bits, p.slots + 2*p.bits, p.runs.length, p.claims, p.batch,
      p.stmt, p.binding.length + 15, p.uniform]
  let header ← addC absorbed (p.stmt + 1)
  checkWords en (← arenaWordsDyn en header 8) (p.binding.take 8)
  let shape := p.binding.drop 8
  checkWords en (← arenaWordsDyn en (← addC header 23) shape.length) shape
  for (r,i) in p.runs.zipIdx do
    let run ← readCells en (← addC cops (5*i)) 5
    checkWords en run [if i == 0 then 1 else 0, if i+1 == p.runs.length then 1 else 0,
      r.tag, r.sends, r.products, r.start, r.cross, r.squeeze, p.uniform+2, p.params+1]
  let base ← SP.shl coeff 1
  let a ← power l (p.exponent - 2)
  let t ← SP.extMul a l
  let batch ← SP.extMul t l
  let pads ← arenaWordsDyn en (← addC base (5 * (p.slots - 2))) 10
  let c0 ← arenaWordsDyn en (← addC base (5 * (p.slots + 2 * p.bits - 2))) 5
  SP.trapIf (← SP.and en (← neqWords (pads ++ c0)
    ((← SP.extToWords a) ++ (← SP.extToWords t) ++ (← SP.extToWords batch))))

/-- Standalone differential harness. Its pointers, transcript and bank
are fixture inputs. Only the check above belongs in a larger verifier. -/
def book (p : Plan) : SemBook :=
  let entry := SP.region 0 "registered_predecessor" 1 do
    let one ← word 1
    let h ← readCells one (← word 0) 7
    let l ← SP.extFromWords ((h.drop 8).take 5)
    let get := fun i => h.getD i one
    check p one (← SP.arg0) (← word 7) (get 5) (get 6) (get 7) (get 4)
      (get 0) (get 1) (get 2) (get 3) (← SP.arg1) l
    return one
  ⟨"registered_predecessor", .keccak256, .retWord, [entry]⟩

def emit (dir : String) : IO Unit := do
  let some p := parse (← IO.FS.readFile (dir ++ "/schedule")) |
    throw (IO.userError "invalid registered predecessor schedule")
  IO.println s!"q{p.bits} runs={p.runs.length} slots={p.slots} claims={p.claims} queries={p.exponent}"
  IO.FS.writeBinFile (dir ++ "/check.sembook") (encodeSemBook (book p))

end PanZk.Zkvm.RegisteredOrdinals

def main (args : List String) : IO Unit :=
  args.forM PanZk.Zkvm.RegisteredOrdinals.emit
