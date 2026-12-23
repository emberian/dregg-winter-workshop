-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Compiler.SlabGadgets
import Dsig.Compiler.SlabKeccak

/-!
# Axiom checks for `SlabGadgets` and `SlabKeccak`

`#assert_std_axioms` on the gadget rows' and the Keccak rows' theorems: each depends only on
`propext`, `Classical.choice` and `Quot.sound`.

The checks are in a module of their own because `Dsig.Tactics.StdAxioms` imports the elaborator, and
`SlabGadgets` and `SlabKeccak` are linked into an executable that does not (`infer-emit`).
-/

open Dsig.Compiler.SlabGadgets in
#assert_std_axioms eqLin_sat_iff andZero_sat_iff sat_iff_pubIo sat_iff_blocks add_no_overflow_sound
  add_no_overflow_complete add_no_overflow_iff addCarryRow_sat_iff addTopRow_sat_iff
  addNoOverflowRows_sat_iff addNoOverflowRows_sound addNoOverflowRows_complete

open Dsig.Compiler.SlabKeccak in
#assert_std_axioms keccakRound_bridge chiRow_sat_iff turboShake12OneBlock_sat_iff turboShake12OneBlock_out
  absorbRow_sat_iff tailRow_sat_iff turboShake256Block50Digest_toWords turboShake12Commit_sat_iff
  turboShake12Commit_sound emitTurboShake12OneBlock_bounded emitTurboShake12Commit_bounded
