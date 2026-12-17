-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3S03Forms
import Dreggference.Evm.P3OrdinaryTape

/-!
# The S03 files `dreggference-p3` includes are the ones Lean compiles

`lake exe emit-p3-graphs Dreggference/Evm` writes three files beside this
one: the graph (`P3S03Graph.encode`), the digest of its gate forms
(`P3S03Forms.digest`) and the ordinary wiring tape with its register fields
(`P3OrdinaryTape.json`). Every library build compares each file with the
definition it came from, here and not in the defining modules, so the
executable still builds when a file is stale and can rewrite it.
-/
namespace Dreggference.Evm

#assert_pinned_graph "P3S03Graph.bin"
#assert_pinned_forms "P3S03Forms.keccak"
#assert_pinned_tape "P3S03Ordinary.json"

end Dreggference.Evm
