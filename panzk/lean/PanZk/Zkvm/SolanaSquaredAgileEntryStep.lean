-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryBase
namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked withG_bwp bit_mask)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)

set_option autoImplicit false

/-- A name for the inline body. Its use in entry is by definitional equality. -/
def stepM (zero one two three kCode : W .u64)
    (curRoot s steward cfg tx at_ me inst newRoot flows swept ptrsB idAst newSteward : DW)
    (curIm : ImplH) (beforeCom : DW) : SemM (W .u64 × W .u64 × W .u64 × W .u64) := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireLeW swept.a s.b
  requireLeW swept.b s.c
  requireLeW swept.a flows.a
  requireLeW swept.b flows.b
  amountM flows.a
  amountM flows.b
  amountM flows.c
  amountM flows.d
  let netIn0 ← flows.a -w swept.a
  let netIn1 ← flows.b -w swept.b
  let g0 ← netIn0 -w flows.c
  let g1 ← netIn1 -w flows.d
  let in0' ← s.b -w swept.a
  let in1' ← s.c -w swept.b
  -- Check post-commitment and compute step context `ctx`
  let postStep ← heldComM zero curIm.digest newRoot newSteward s.a in0' in1'
  let ctx ← chainM z [inst, tx, me, ⟨at_.a, at_.b, g0, g1⟩, beforeCom, postStep]
  -- Check `tb` tapes `[1]=hd=[curRoot, newRoot, ctx]`, `[2]=inn=[flows.a, flows.b]`, `[3]=out=[flows.c, flows.d]`
  let tb := ptrsB.c
  let (hdBase, hdLen) ← consReadW (← addKW tb 1#64).toConsPtr
  requireEqW hdLen three
  sameD (← readD hdBase) curRoot
  sameD (← readD (← addKW hdBase 2#64)) newRoot
  sameD (← readD (← addKW hdBase 4#64)) ctx
  let (inBase, inLen) ← consReadW (← addKW tb 2#64).toConsPtr
  requireEqW inLen two
  sameD (← readD inBase) ⟨flows.a, zero, zero, zero⟩
  sameD (← readD (← addKW inBase 2#64)) ⟨flows.b, zero, zero, zero⟩
  let (outBase, outLen) ← consReadW (← addKW tb 3#64).toConsPtr
  requireEqW outLen two
  sameD (← readD outBase) ⟨flows.c, zero, zero, zero⟩
  sameD (← readD (← addKW outBase 2#64)) ⟨flows.d, zero, zero, zero⟩
  -- Compute `dig` (Fiat-Shamir seed for 3 ports: asset0, asset1, guard=0) and check `rounds` challenges
  let f2 ← hashD z (← hashD z z)
  let f1 ← hashD ⟨flows.b, zero, zero, zero⟩ (← hashD ⟨flows.d, zero, zero, zero⟩ f2)
  let f0 ← hashD ⟨flows.a, zero, zero, zero⟩ (← hashD ⟨flows.c, zero, zero, zero⟩ f1)
  let dig ← hashD ctx (← hashD curRoot (← hashD newRoot f0))
  fsCheckM zero dig curIm.rounds tb
  -- Execute the verifier program `curIm.codePtr`!
  let sp ← hashAllocW tb zero ptrsB.d zero
  let _ ← callW kCode curIm.codePtr sp.fromHashPtr
  -- Steward must sign `ctx` whenever `Committed` (`cfg.b == 1`) OR whenever `steward` changes
  let isComm ← eqW cfg.b one
  let stewChanged ← ~w (← eqD newSteward steward)
  let needStewSig ← isComm ||w stewChanged
  withGuard needStewSig (do
    let (sNonce, sSalt, sSig, sKsib) ← hashReadW idAst.d.toHashPtr
    signedAgileM ctx steward sNonce sSalt sSig sKsib zero)
  pure (g0, g1, in0', in1')

#assert_std_axioms stepM

end PanZk.Zkvm.SolanaSquared.Agile
