-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3S03Forms
import Dreggference.Evm.P3OrdinaryTape
import Dreggference.Evm.P3ExitTape
import Dreggference.Evm.P3ExitForms

/-!
# The P3 files `dreggference-p3` includes are the ones Lean compiles

`lake exe emit-p3-graphs Dreggference/Evm` writes six files beside this
one: the S03 graph (`P3S03Graph.encode`), its key (`P3S03Forms.key`, which
`P3LocalLink.vk` is and the crate's build compares with the key it proves
under), the digest of its gate forms
(`P3S03Forms.digest`), the S03 ordinary wiring tape with its register fields
(`P3OrdinaryTape.json s03`), the ExitP graph with its EVM wiring schedule,
the ordinary tape and the extra kernel (`P3ExitTape.exitJson`), and the
digest of the ExitP gate forms (`P3ExitForms.digest`). Every library build
compares each file with the definition it came from, here and not in the
defining modules, so the executable still builds when a file is stale and can
rewrite it.
-/
namespace Dreggference.Evm
open P3OrdinaryTape P3ExitTape

#assert_pinned_graph "P3S03Graph.bin"
#assert_pinned_key "P3S03Graph.key" "P3S03Graph.bin"
#assert_pinned_forms "P3S03Forms.keccak"
#assert_pinned_tape s03 "P3S03Ordinary.json"
#assert_pinned_exit "ExitP.json"
#assert_pinned_exit_forms "ExitPForms.keccak"

end Dreggference.Evm
