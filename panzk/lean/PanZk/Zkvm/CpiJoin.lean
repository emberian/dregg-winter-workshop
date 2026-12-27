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
it). Routes 1 and 2 put the ordered caller and callee in the
same transaction with no exits. The book fixes the number of accounts
on each side of that pair. The terms pin all of their keys. For two joined accounts the salt commits the caller's
gains. The callee recomputes this salt from the additive inverses of its
own gains. This prevents diverting the debit to a transaction fee provided
both registered accounts enforce complementary routes. With more accounts
the join allows token transfers only. The ledger checks conservation. This is a transaction-level invocation,
without a synchronous return stack or the sBPF syscall ABI.
-/
namespace PanZk.Zkvm.SolanaSquared.CpiJoin

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

/-- Accounts around the caller/callee pair, two cells per account. -/
def blocksM (p : W .u64) : Nat → SemM (List DW)
  | 0 => pure []
  | n + 1 => do
    let d ← readD p
    let q ← addKW p 2#64
    let ds ← blocksM q n
    pure (d :: ds)

/-- Copy precisely those output words that both verifiers state. -/
def copyM (rv hid zero : W .u64) (i : Nat) : Nat → SemM (W .u64)
  | 0 => pure zero
  | n + 1 => do
    let w ← wordM rv (nameWords + outsAt + i)
    let u ← wordM hid (nameWords + 8 + i)
    requireEqW w u
    let tail ← copyM rv hid zero (i + 1) n
    let cell ← consAllocW w tail
    pure cell.fromConsPtr

def routeM (zero route : W .u64) (peer salt key stated : DW) (left right : List DW) : SemM Unit := do
  requireLtW route (← constW 3#64)
  let active ← neZeroW route
  let eq ← eqDM key peer
  requireW (← ~w (← andW active eq))
  let first ← eqW route (← constW 1#64)
  let a ← muxD first key peer
  let b ← muxD first peer key
  let z : DW := ⟨zero, zero, zero, zero⟩
  let init ← hashD salt z
  let tx ← chainM z (init :: (left ++ a :: b :: right))
  let expected ← muxD active tx stated
  sameD expected stated

/-- The transaction hash itself omits the fee. Bind the signed deltas
in the salt, with the caller as the positive orientation. -/
def paymentM (others : Nat) (seed : DW) (zero route asset cash amount : W .u64) : SemM DW := do
  if others = 0 then
    let tag ← constW 0x5353515041593031#64
    let first ← eqW route (← constW 1#64)
    let nc ← subW zero cash
    let na ← subW zero amount
    let c ← muxW first cash nc
    let a ← muxW first amount na
    hashD seed ⟨tag, asset, c, a⟩
  else
    requireEqW cash zero
    pure seed

/-- Two verifier bases, asset and route, peer, salt, and surrounding accounts.
The salt is per transaction. All other parameters are registration data. -/
def entry (before after : Nat) : SemM (W .u64) := do
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let bases ← consReadW zero.toConsPtr
  let params ← consReadW (← constW 1#64).toConsPtr
  let peer ← readD (← constW 2#64)
  let salt ← readD (← constW 4#64)
  let left ← blocksM (← constW 6#64) before
  let right ← blocksM (← constW (BitVec.ofNat 64 (6 + 2 * before))) after
  let guest ← childM bases.1
  let policy ← childM bases.2
  let shape ← fourM (fun i => wordM guest (0 + i)) 0
  let gate ← fourM (fun i => wordM policy (0 + i)) 0
  let args ← fourM (fun i => wordM guest (nameWords + i)) instAt
  let tag ← constW 0x5353514350493031#64
  let terms ← chainM z (⟨tag, params.1, params.2, zero⟩ :: peer :: shape :: args :: gate :: (left ++ right))
  sameD terms (dwAt 6)
  requireEqW (← wordM guest (nameWords + 10)) zero
  let pre ← fourM (fun i => wordM guest (nameWords + i)) preAt
  sameD pre (dwAt 2)
  let post ← fourM (fun i => wordM guest (nameWords + i)) settledAt
  sameD (← fourM (fun i => wordM policy (nameWords + i)) 0) pre
  sameD (← fourM (fun i => wordM policy (nameWords + i)) 4) post
  sameD (← fourM (fun i => wordM policy (nameWords + i)) 25) terms
  let key ← fourM (fun i => wordM guest (nameWords + i)) (outsAt + 9)
  let tx ← fourM (fun i => wordM guest (nameWords + i)) (outsAt + 3)
  let cash ← wordM guest (nameWords + outsAt + 1)
  let amount ← wordM guest (nameWords + outsAt + 2)
  let paid ← paymentM (before + after) salt zero params.2 params.1 cash amount
  routeM zero params.2 peer paid key tx left right
  let root ← allocD post
  let outs ← copyM guest policy zero 0 17
  let ret ← consAllocW root.fromHashPtr outs
  pure ret.fromConsPtr

def bookFor (before after : Nat) : SemBook :=
  { name := "ssq_cpi_join_v1"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := TransparentMachine.machineBook.srcs ++ [SemM.regionC 9 "cpi_join" 1 8 (entry before after)] }

def book := bookFor 0 0

def emit (dest : String) (before after : Nat := 0) : IO Unit := do
  unless before + after ≤ 62 do throw (IO.userError "at most 64 accounts in a joined manifest")
  IO.FS.writeBinFile dest (encodeStateBook (bookFor before after) ⟨4, 17⟩)

#assert_std_axioms entry bookFor book
end PanZk.Zkvm.SolanaSquared.CpiJoin
