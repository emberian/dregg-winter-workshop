import PanZk.Zkvm.Slice
import PanZk.Pancake.Codec

open PanZk.Pancake PanZk.Compile PanZk.Zkvm

/-! `panzk-zkvm-emit`: print the externalized slice as a crepLang program, in the S-expression
syntax of `spec/FORMAT.md`. `crates/panzk-zkvm/sha-msg.py` wraps it in a `crep-eval` vector with the
states of one run, and `panzk-emit` compiles that vector. -/

def main : IO Unit :=
  IO.println (Sexp.render (Crep.encodeProg sliceExt.toCrep))
