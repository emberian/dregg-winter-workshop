-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3ExitTape

/-!
# The conditions on the S03 and ExitP graphs and tapes, evaluated

The theorems about the deployed evaluators take `tight s03`, `tight exitp` and `kernelTight` as
hypotheses: every cheaper expression was accepted against the normal form of its plain sum, the
scheduled program replays to the compiled results, and the program fits the interpreter. The
layouts take `P3S03Graph.fits` and `P3ExitGraph.fits`. Each is a closed `Bool`, too large for the
kernel, that this module evaluates with the compiler's evaluator.
-/
namespace Dreggference.Evm
open P3OrdinaryTape P3ExitTape

#guard P3S03Graph.fits
#guard tight s03
#guard P3ExitGraph.fits
#guard tight exitp
#guard kernelTight

end Dreggference.Evm
