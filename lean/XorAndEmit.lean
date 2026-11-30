import PanZk.Zkvm.Sha256XorAnd

open PanZk.Zkvm.XorAnd PanZk.Zkvm.Sha256XorAnd

/-! `panzk-xorand-emit sha256` | `panzk-xorand-emit check PATH`

Print `shaCircuit`, the SHA-256 compression of `PanZk.Zkvm.Sha256XorAnd`, as text:

    xorand inputs I rows R outputs O
    OUT | C W... | C W... | C W...        (R lines: the row  w(OUT) = A(w) B(w) + C(w))
    C W...                                (O lines: the output forms)

where each form is its constant bit `C` (`0` or `1`) followed by its wires. The inputs are wires
`0 .. I - 1`: `H_in` word `i` bit `j` at `32 i + j`, the block word `i` bit `j` at
`256 + 32 i + j`. Output `32 i + j` is bit `j` of word `i` of `H_out`. `sha256_xorand_sound`
is what this text means; `crates/panzk-xorand` checks it. `check PATH` exits `0` exactly when
the file at `PATH` is this text byte for byte: it is how the committed artifact
(`crates/panzk-xorand/artifacts/sha256.xorand`) is tied to `shaCircuit`. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | ["sha256"] => IO.print (renderCircuit shaCircuit); return 0
  | ["check", path] =>
    if (← IO.FS.readFile path) == renderCircuit shaCircuit then
      IO.println s!"{path}: is shaCircuit"; return 0
    else
      IO.eprintln s!"{path}: is not shaCircuit"; return 1
  | _ => IO.eprintln "usage: panzk-xorand-emit sha256 | panzk-xorand-emit check PATH"; return 2
