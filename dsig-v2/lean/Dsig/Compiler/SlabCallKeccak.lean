import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabKeccak

/-!
# `Dsig.Compiler.SlabCallKeccak` — the `Keccak-f[1600]` permutation as a declared coprocessor

`keccakFCo` is the coprocessor a circuit calls for a full Keccak permutation: 25 input words,
25 output words, `out = keccakF in` (`Dsig.Compiler.SlabKeccak.keccakF`). `dsig_slab::slab_circuit`
runs the tag `keccak-f1600` with `KeccakInPlaceCo` on the circuit's own words;
`Dsig.Verifier.SlbcCheckC.checkSlcl` decides it in scalar code (`SlbcCheckCSound.checkSlcl_iff`).
`PanZk.Keccak.KeccakCall` writes it as rows (`gadget`) and lifts row circuits to calls of it.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabKeccak

set_option autoImplicit false

/-- `Keccak-f[1600]`: the 25 output words are `keccakF` of the 25 input words. -/
def keccakFCo : Coprocessor where
  tag := "keccak-f1600"
  ins := 25
  outs := 25
  Rel := fun i o => i.length = 25 ∧ o.length = 25 ∧
    ∀ k, k < 25 → o.getD k 0 = keccakF (fun j => i.getD j 0) k

end Dsig.Compiler.SlabCall
