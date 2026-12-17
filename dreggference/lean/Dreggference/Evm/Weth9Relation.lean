-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Lift
import Dreggference.Evm.SymSimp

/-!
# WETH9's `transfer` as a three-path relation

`transferRel` is `Tree.simp` of the tree lifted from the deployed bytes, and `transfer_rel`
states that the frame's run is that relation. Printed, it reads:

```
if iszero(callvalue) ≠ 0:
  charge 484; sload keccak(caller ‖ 3)
  if iszero(lt(S[keccak(caller ‖ 3)], cd[36])) ≠ 0:
    charge 191; sload keccak(caller ‖ 3)
    charge 16;  sstore keccak(caller ‖ 3) := S[keccak(caller ‖ 3)] - cd[36]
    charge 107; sload keccak(mask160 & cd[4] ‖ 3)
    charge 16;  sstore keccak(mask160 & cd[4] ‖ 3) := S'[keccak(mask160 & cd[4] ‖ 3)] + cd[36]
    log Transfer(caller, mask160 & cd[4]; cd[36])
    charge 1948; return 1
  else: charge 31; revert
else: charge 285; revert
```

where `S'` is the store after the first write, so a transfer to oneself reads the debited
balance. The transformation removed 868 of 876 gas charges, 5 of 8 paths (the three
allowance paths are dead: `caller = caller`), 11 of 14 storage reads, 8 of 10 writes and 3 of 4
logs; the two exact numbers are the `example`s below.

`transferFrom`, `approve` and `allowance` are lifted the same way (`transferFrom_rel`,
`approve_rel`, `allowance_rel`). For `transferFrom` the sender is a call data word, so the
allowance paths stay; two of its eight paths test `eq(src, caller)` twice with opposite results,
so no call takes them. The rewrites take 821 gas charges to 32. `approve` and `allowance` keep
their two paths (no value sent, or revert) with 157 and 151 charges become 3.
-/

namespace Dreggference.Evm.Weth9
open Jaune Dreggference.Evm.Sym
set_option autoImplicit false

def transferRel : Tree := transferTree.simp
def balanceOfRel : Tree := balanceOfTree.simp
def transferFromRel : Tree := transferFromTree.simp
def approveRel : Tree := approveTree.simp
def allowanceRel : Tree := allowanceTree.simp

theorem transfer_rel (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 64) (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = transferRel.run { ctx, store := storeOf ctx s } (strip s) :=
  (transfer_run ctx hcode args hargs hcd s hs hm).trans (Tree.run_simp _ _ _).symm

theorem balanceOf_rel (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 32) (hcd : ctx.calldata = [0x70, 0xa0, 0x82, 0x31] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = balanceOfRel.run { ctx, store := storeOf ctx s } (strip s) :=
  (balanceOf_run ctx hcode args hargs hcd s hs hm).trans (Tree.run_simp _ _ _).symm

theorem transferFrom_rel (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 96) (hcd : ctx.calldata = [0x23, 0xb8, 0x72, 0xdd] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = transferFromRel.run { ctx, store := storeOf ctx s } (strip s) :=
  (transferFrom_run ctx hcode args hargs hcd s hs hm).trans (Tree.run_simp _ _ _).symm

theorem approve_rel (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 64) (hcd : ctx.calldata = [0x09, 0x5e, 0xa7, 0xb3] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = approveRel.run { ctx, store := storeOf ctx s } (strip s) :=
  (approve_run ctx hcode args hargs hcd s hs hm).trans (Tree.run_simp _ _ _).symm

theorem allowance_rel (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 64) (hcd : ctx.calldata = [0xdd, 0x62, 0xed, 0x3e] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = allowanceRel.run { ctx, store := storeOf ctx s } (strip s) :=
  (allowance_run ctx hcode args hargs hcd s hs hm).trans (Tree.run_simp _ _ _).symm

set_option maxRecDepth 100000 in
example : transferTree.census =
    { charges := 876, sloads := 14, sstores := 10, logs := 4, branches := 7, leaves := 8 } := by
  decide +kernel

set_option maxRecDepth 100000 in
example : transferRel.census =
    { charges := 8, sloads := 3, sstores := 2, logs := 1, branches := 2, leaves := 3 } := by
  decide +kernel

set_option maxRecDepth 100000 in
example : transferFromRel.census =
    { charges := 32, sloads := 14, sstores := 10, logs := 4, branches := 7, leaves := 8 } := by
  decide +kernel

set_option maxRecDepth 100000 in
example : approveRel.census =
    { charges := 3, sloads := 0, sstores := 1, logs := 1, branches := 1, leaves := 2 } := by
  decide +kernel

set_option maxRecDepth 100000 in
example : allowanceRel.census =
    { charges := 3, sloads := 1, sstores := 0, logs := 0, branches := 1, leaves := 2 } := by
  decide +kernel

end Dreggference.Evm.Weth9
