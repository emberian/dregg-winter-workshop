import RetentionTree

/- The trusted adapter reconstructs point pins from the complete
   receiver-checked capture. The untrusted plan supplies only leaf
   positions and ordered joins, never a policy value. -/
namespace RetentionTree

private def point (s : String) : Option Point := do
  let [a,b,c,d] := s.splitOn ":" | none
  return ⟨← a.toNat?, ← b.toNat?, ← c.toNat?, ← d.toNat?⟩

private def parseTree (xs : Array Point) (s : String) : Option Tree := do
  let mut stack : List Tree := []
  for token in s.splitOn "," do
    if token = "+" then
      let r :: l :: tail := stack | none
      stack := .join l r :: tail
    else if token = "empty" then
      stack := .empty (← xs[0]?) :: stack
    else
      let i ← token.toNat?
      stack := .edge (← xs[i]?) :: stack
  let [result] := stack | none
  return result

/-- The update ordinal is absolute. Enforce that every leaf uses
    exactly its authenticated preimage, even on a repeated slot. -/
private def lookup (xs : Array Point) (a : Point) : Next := fun p => do
  let offset := p.index - a.index
  let here ← xs[offset]?
  if here = p then xs[offset+1]? else none

private def reduceLine (line : String) : Option String := do
  let [h,i,path,ops] := line.splitOn " " | none
  let xs := (← (path.splitOn ",").mapM point).toArray
  let a ← xs[0]?
  let b ← xs.back?
  let now ← h.toNat?
  let issued ← i.toNat?
  if issued > now + 10 then return "future"
  let tree ← parseTree xs ops
  let k ← decideTree (lookup xs a) now a b tree
  let watermark := min now (k + 53430)
  return s!"{k} {watermark} {decide (k ≤ issued)} {decide (watermark - issued ≤ 53430)}"

-- Read the caller's cases at execution time. Compiling the module in Lake
-- must neither require a capture nor cache answers for another caller.
def run : IO Unit := do
  let some file ← IO.getEnv "DWW_RETENTION_CASES" | throw (IO.userError "missing cases")
  let cases ← IO.FS.readFile file
  for line in cases.splitOn "\n" do
    if !line.isEmpty then IO.println ((reduceLine line).getD "refused")

end RetentionTree

def main : IO Unit := RetentionTree.run
