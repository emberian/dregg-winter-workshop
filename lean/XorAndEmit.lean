import PanZk.Zkvm.Sha256XorAnd

open PanZk.Zkvm.XorAnd PanZk.Zkvm.Sha256XorAnd

/-! `panzk-xorand-emit sha256`

Print `shaCircuit`, the SHA-256 compression of `PanZk.Zkvm.Sha256XorAnd`, as text:

    xorand inputs I rows R outputs O
    OUT | C W... | C W... | C W...        (R lines: the row  w(OUT) = A(w) B(w) + C(w))
    C W...                                (O lines: the output forms)

where each form is its constant bit `C` (`0` or `1`) followed by its wires. The inputs are wires
`0 .. I - 1`: `H_in` word `i` bit `j` at `32 i + j`, the block word `i` bit `j` at
`256 + 32 i + j`. Output `32 i + j` is bit `j` of word `i` of `H_out`. `sha256_xorand_sound`
is what this text means; `crates/panzk-xorand` checks it. -/

def renderLin (l : Lin) : String :=
  String.intercalate " " ((if l.c then "1" else "0") :: l.ws.map toString)

def renderRow (r : Row) : String :=
  s!"{r.out} | {renderLin r.a} | {renderLin r.b} | {renderLin r.c}"

def renderCircuit (C : Circuit) : String :=
  let header := s!"xorand inputs {C.inputs} rows {C.rows.length} outputs {C.outputs.length}"
  String.intercalate "\n" (header :: C.rows.map renderRow ++ C.outputs.map renderLin) ++ "\n"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["sha256"] => IO.print (renderCircuit shaCircuit); return 0
  | _ => IO.eprintln "usage: panzk-xorand-emit sha256"; return 2
