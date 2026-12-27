-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.SolanaSquaredMosaicLeg

/-!
# A bound contract call with a client-proved private predicate

The first child is a 4/17 state program (in particular an RV64 KV leg).
The second is the Common128 hiding receiver of a registered word circuit.
Its 25 public words are pre, post and all 17 outputs. Its 32 context bytes
are the account terms. Thus neither the heap nor the batch needs its witness.
The two child descriptors, guest arguments, asset and route are registration
data. A descriptor of a different kind must never be registered in their place.

Route 0 leaves the transaction manifest to the guest (the KV bundle checks
it). Routes 1 and 2 require exactly the ordered caller and callee with no
exits, one as the first and the other as the second account. The ledger
checks both legs and conservation. This is a transaction-level invocation,
without a synchronous return stack or the sBPF syscall ABI.
-/
namespace PanZk.Zkvm.SolanaSquared.CpiJoin

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

/-- The two verifier bases, asset and route occupy two cells, then the
peer account and salt. Each child supplies its own authenticated name. -/
def entry : SemM (W .u64) := do
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (rv, hid) ← consReadW zero.toConsPtr
  let (asset, route) ← consReadW (← constW 1#64).toConsPtr
  let peer ← readD (← constW 2#64)
  let salt ← readD (← constW 4#64)
  let guest ← childM rv
  let policy ← childM hid
  let shape ← fourM (fun i => wordM guest (0 + i)) 0
  let gate ← fourM (fun i => wordM policy (0 + i)) 0
  let rd := fun i => wordM guest (nameWords + i)
  let args ← fourM rd instAt
  let tag ← constW 0x5353514350493031#64
  let terms ← chainM z [⟨tag, asset, route, zero⟩, peer, shape, args, gate]
  sameD terms (dwAt 6)
  requireEqW (← rd 10) zero
  let pre ← fourM rd preAt
  sameD pre (dwAt 2)
  let post ← fourM rd settledAt
  let mut outs := #[]
  for i in [0:17] do
    outs := outs.push (← rd (outsAt + i))
  let mut j := nameWords
  for w in pre.wires ++ post.wires ++ outs.toList ++ terms.wires do
    requireEqW w (← wordM policy j)
    j := j + 1
  requireLtW route (← constW 3#64)
  whenW (← neZeroW route) (do
    let key ← fourM rd (outsAt + 9)
    requireW (← ~w (← eqDM key peer))
    let first ← eqW route (← constW 1#64)
    let a ← muxD first key peer
    let b ← muxD first peer key
    let tx ← chainM z [← hashD salt z, a, b]
    sameD tx (← fourM rd (outsAt + 3)))
  MosaicLeg.packOuts post outs.toList zero

def book : SemBook :=
  { name := "ssq_cpi_join_v1"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := TransparentMachine.machineBook.srcs ++ [SemM.regionC 9 "cpi_join" 1 8 entry] }

def emit (dest : String) : IO Unit :=
  IO.FS.writeBinFile dest (encodeStateBook book ⟨4, 17⟩)

#assert_std_axioms entry book
end PanZk.Zkvm.SolanaSquared.CpiJoin
