-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3AirTranscript

/-!
# The AIR verifiers' closing values after the evaluator calls, and the final check

After its two `invoke`s, `P3AirCommon.direct` stores at `a` the XOR of the evaluators' first words
(at `aux` and `aux + 64`) and at `b` the masks' word XOR their second words (`aux + 32`,
`aux + 96`). The evaluators' words need not be packed field elements one by one; only the XORs are
(`P3AirClosing`). These are plain word stores (`stores_run`). With them `finish final` reverts
or continues with `σ + W·C = V·y` (`direct_finish`), `C`, `V` the field elements the two XORs
pack, `y` the claimed value at call-data byte `final`.

Partial correctness: any exceptional halt is allowed; a failed check reverts.
-/

namespace Dreggference.Evm.P3AirDirect
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken IsRevertOrHalt)
open Dreggference.Evm.P3WideTimes (word)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep)
open Dreggference.Evm.P3WideRead (hp hq Rows Limbs)
open Dreggference.Evm.P3AirMaskTable (small_mod)
open Dreggference.Evm.P3OrdinaryNibble (up_apart)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dsig.Piop CommRingOps
set_option autoImplicit false

open Dreggference.Evm.P3AirCommon in
/-- The two stores that end `direct`. -/
def stores : EvmStmt := EvmDsl.seqList [
  put a (EvmDsl.eXor (g aux) (g (aux + 64))),
  put b (EvmDsl.eXor (g mask) (EvmDsl.eXor (g (aux + 32)) (g (aux + 96))))]

theorem stores_run (cd : Bytes) (G : Nat → UInt8) :
    prun cd stores (G, []) = some (upd (upd G 0x580 (word (val G 0x1900 ^^^ val G 0x1940))) 0x5a0
      (word (val G 0x620 ^^^ (val G 0x1920 ^^^ val G 0x1960))), []) := by
  simp only [stores, P3AirCommon.put, P3AirCommon.g, P3AirCommon.c, P3AirCommon.aux, P3AirCommon.mask,
    P3AirCommon.a, P3AirCommon.b, EvmDsl.mstore, EvmDsl.eXor, EvmDsl.binOp, EvmDsl.eMload, EvmDsl.unOp,
    EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore, P3AirMaskTable.pstep_xor, small_mod (show 0x1900 < 2 ^ 64 by decide),
    small_mod (show 0x1940 < 2 ^ 64 by decide), small_mod (show 0x1920 < 2 ^ 64 by decide),
    small_mod (show 0x1960 < 2 ^ 64 by decide), small_mod (show 0x620 < 2 ^ 64 by decide),
    small_mod (show 0x580 < 2 ^ 64 by decide), small_mod (show 0x5a0 < 2 ^ 64 by decide)]
  rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega)]

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- **The closing check after the evaluator calls**: over the byte tables, when the XOR of the
evaluators' first words packs `C`, the masks' word XOR their second words packs `V`, and the
words at `sigma` and `wt` pack `σ` and `W`, the stores and `finish final` revert or continue with
`σ + W·C = V·y`, `y` the element whose limbs the call data holds at `final`. -/
theorem direct_finish (hR : HaltOk R) (hRev : ∀ o, IsRevertOrHalt o → R o)
    (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank) (final : Nat) (hf : final < 2 ^ 64)
    {G : Nat → UInt8} (hT : Rows 0x2400 G) {σ W C V y : F} (hy : Limbs ctx.calldata final y)
    (hC : val G 0x1900 ^^^ val G 0x1940 = rep C) (hV : val G 0x620 ^^^ (val G 0x1920 ^^^ val G 0x1960) = rep V)
    (vs : val G 0x480 = rep σ) (vw : val G 0x4a0 = rep W) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun t => ∃ G', Line w G' [] t ∧ add σ (mul W C) = mul V y) R
      (.seq stores (P3AirCommon.finish final)) := by
  refine hp hR (stores_run ctx.calldata G) ?_
  rw [hC, hV]
  refine P3AirFinish.finish_spec hR hRev hfn hrank final hf
    (P3AirTranscript.rows_keep hT fun q hq => by rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)])
    hy ?_ ?_ ?_ (val_word _ _ (P3WideField.rep_lt _))
  · rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), vs]
  · rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), vw]
  · rw [ap32 _ _ _ _ (by omega)]; exact val_word _ _ (P3WideField.rep_lt _)

#assert_std_axioms stores_run direct_finish

end Dreggference.Evm.P3AirDirect
