import WitnessEnc.XorAndBqs

/-! `witnessenc-emit ARTIFACT H0 .. H7 T0 .. T7`: read a panzk XOR-AND circuit (the text
`panzk-xorand-emit` prints), fix input wires `0 .. 255` to the bits of `H0 .. H7` (bit `j` of
word `i` at wire `32 i + j`), leave the other inputs free, require output `k` to be bit `k % 32`
of `T_{k / 32}`, run `WitnessEnc.toBqs`, and print the system: the unknown count, then one
constraint per line with every form normalized (terms merged, zero terms dropped, sorted by
unknown, coefficients reduced to `0 .. q - 1`). The Rust test `agrees_with_the_lean_translation`
prints its own system the same way and compares. -/

open WitnessEnc PanZk.Zkvm.XorAnd

def noSpace (s : String) : String := String.ofList (s.toList.filter (fun ch => !ch.isWhitespace))

def parseLin (s : String) : Option Lin :=
  match (s.splitOn " ").filter (· ≠ "") with
  | c :: ws => do
    let c ← (match c with | "0" => some false | "1" => some true | _ => none)
    let ws ← ws.mapM String.toNat?
    pure ⟨c, ws⟩
  | [] => none

def parseCircuit (text : String) : Option Circuit := do
  let lines := (text.splitOn "\n").filter (fun l => noSpace l ≠ "")
  match lines with
  | header :: rest =>
    match (header.splitOn " ").filter (· ≠ "") with
    | ["xorand", "inputs", i, "rows", r, "outputs", o] =>
      let i ← i.toNat?
      let r ← r.toNat?
      let o ← o.toNat?
      if rest.length ≠ r + o then none else
      let rows ← (rest.take r).mapM fun l =>
        match l.splitOn "|" with
        | [out, a, b, c] => do
          let out ← (noSpace out).toNat?
          pure (⟨out, ← parseLin a, ← parseLin b, ← parseLin c⟩ : Row)
        | _ => none
      let outs ← (rest.drop r).mapM parseLin
      pure ⟨i, rows, outs⟩
    | _ => none
  | [] => none

/-- Merge, drop zeros, sort, reduce mod `q`. -/
def normalize (f : Form) : List (Nat × Nat) :=
  let ins : List (Nat × Int) → Nat × Int → List (Nat × Int) := fun acc (i, c) =>
    let rec go : List (Nat × Int) → List (Nat × Int)
      | [] => [(i, c)]
      | (j, d) :: t => if i < j then (i, c) :: (j, d) :: t else if i = j then (j, c + d) :: t else (j, d) :: go t
    go acc
  let merged := f.foldl ins []
  (merged.filterMap fun (i, c) => let r := c % Q; if r = 0 then none else some (i, r.toNat))

def showForm (f : Form) : String :=
  match normalize f with
  | [] => "-"
  | ts => " ".intercalate (ts.map fun (i, c) => s!"{i}:{c}")

def showCon (k : Con) : String :=
  " | ".intercalate (k.prods.map fun (a, b) => s!"{showForm a} ; {showForm b}") ++ " = " ++ showForm k.c

def wordBits (w : Nat) : List Bool := (List.range 32).map fun j => w.testBit j

def main (args : List String) : IO UInt32 := do
  match args with
  | path :: words =>
    let nums := words.filterMap String.toNat?
    if nums.length ≠ 16 then
      IO.eprintln "usage: witnessenc-emit ARTIFACT H0..H7 T0..T7"; return 1
    let some c := parseCircuit (← IO.FS.readFile path) | IO.eprintln "cannot parse circuit"; return 1
    let hin := (nums.take 8).flatMap wordBits
    let target := (nums.drop 8).flatMap wordBits
    let fixed := hin.map some ++ List.replicate (c.inputs - 256) none
    let st := toBqs c fixed (target.map some)
    IO.println s!"unknowns {st.next - 1} constraints {st.cons.length}"
    for k in st.cons do IO.println (showCon k)
    return 0
  | [] => IO.eprintln "usage: witnessenc-emit ARTIFACT H0..H7 T0..T7"; return 1
