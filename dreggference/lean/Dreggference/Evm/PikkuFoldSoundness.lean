-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTransform

/-!
## Soundness of the compiled PikkuFold receipt entry points

The reference decodes the wire and replays the transcript from calldata.
Both selectors share the same implication for a nonzero return. The only
initial machine-state requirement is the empty operand stack.
-/

namespace Dreggference.Evm.PikkuFoldSeam
open Jaune Dreggference.Evm EvmDsl
open Reference
set_option autoImplicit false

theorem pkf_true_accepts {ctx : CallContext} {code : ByteArray}
    (hc : pikkuFoldVerifierProg.compile = .ok code) (hcode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (empty : s.machine.stack = []) :
    Accepts (∃ k, (Reference.wire ctx.calldata k).accepted) (Frame.run ⟨0,ctx,s⟩) :=
  Stream.accepts_of_transform hc hcode hsel s empty (Stream.transform_refines ctx s.world)

end Dreggference.Evm.PikkuFoldSeam

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.transform_refines
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rounds_refine
  Dreggference.Evm.PikkuFoldSeam.pkf_true_accepts
