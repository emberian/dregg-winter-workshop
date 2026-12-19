-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Prove
import Dreggference.Evm.SymGas

/-!
# The gas of WETH9's `transfer`

`transferPath_spine`: the path of `transfer` that passes both checks charges 484, reads the
sender's balance slot, charges 191, reads it again, charges 16, writes it, charges 107, reads
the recipient's slot, charges 16, writes it, logs, and charges 1,948 (kernel evaluation of the
lifted tree).

`transfer_of_gas`: `Weth9.transfer_of` without its "halts exceptionally" case. In a frame that
is not static, under rules with EIP-2929 access, one gas dimension, net-metered `SSTORE` and the
stipend sentry, for a transfer between two distinct balance slots that are nonzero, unchanged
since the transaction started and written to other nonzero values: with at least
`8,662 + pA + pB` gas at the first instruction (`pA`, `pB` the price of the first read of each
slot: 100 warm, 2,100 cold), the run returns `1`, leaves exactly that much less gas and the
refund counter it found. The frame's gas is not assumed: it is compared.
-/

namespace Dreggference.Evm.Weth9
open Jaune Dreggference.Evm.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

set_option maxRecDepth 100000 in
/-- The gas-relevant nodes of the transfer path, their keys and values named from the path's
spec and writes. -/
theorem transferPath_spine : transferPath.2.spine =
    [.charge 484, .sload (transferSpec.plan.loads.getD 0 (.lit 0)), .charge 191,
     .sload (transferSpec.plan.loads.getD 0 (.lit 0)), .charge 16,
     .sstore (transferPath.2.writes.getD 0 (.lit 0, .lit 0)).1 (transferPath.2.writes.getD 0 (.lit 0, .lit 0)).2,
     .charge 107, .sload (transferSpec.plan.loads.getD 1 (.lit 0)), .charge 16,
     .sstore (transferPath.2.writes.getD 1 (.lit 0, .lit 0)).1 (transferPath.2.writes.getD 1 (.lit 0, .lit 0)).2,
     .log, .charge 1948] := by
  decide +kernel


/-- The sender's balance slot as the lifted transfer reads it: the first key the path loads
(`balanceOf[msg.sender]`), evaluated at the call. -/
def senderSlot (ctx : CallContext) (s : Frame.State) : U256 :=
  (transferSpec.plan.loads.getD 0 (.lit 0)).eval { ctx, store := storeOf ctx s }

/-- The recipient's balance slot: the second key the path loads (`balanceOf[dst]`). -/
def recipientSlot (ctx : CallContext) (s : Frame.State) : U256 :=
  (transferSpec.plan.loads.getD 1 (.lit 0)).eval { ctx, store := storeOf ctx s }

set_option maxRecDepth 100000 in
/-- The path's published keys are the two balance slots of the call. -/
theorem transfer_slots {w : Nat → BitVec 64} (pub : List WWord) (hlen : pub.length = transferSpec.size)
    (hP : ∀ env, PathHyp w env transferSpec pub → PathConcl w env transferSpec pub)
    (ctx : CallContext) (s : Frame.State)
    (hvalue : pubNat (pub.map (·.val w)) 0 = ctx.value.toNat)
    (hcaller : pubNat (pub.map (·.val w)) 1 = ctx.caller.toU256.toNat)
    (hwad : pubNat (pub.map (·.val w)) 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat)
    (hto : pubNat (pub.map (·.val w)) 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat)
    (hreadA : (storeOf ctx s (Nat.toU256 (pubNat (pub.map (·.val w)) 4))).toNat = pubNat (pub.map (·.val w)) 6)
    (hreadB : (storeOf ctx s (Nat.toU256 (pubNat (pub.map (·.val w)) 5))).toNat = pubNat (pub.map (·.val w)) 7) :
    senderSlot ctx s = Nat.toU256 (pubNat (pub.map (·.val w)) 4) ∧ recipientSlot ctx s = Nat.toU256 (pubNat (pub.map (·.val w)) 5) := by
  have hw : transferRel.walk transferDirs = some (transferPath.1, transferPath.2) := transfer_walk
  obtain ⟨hnl, hcs, _, _, _⟩ := transferSpec_shape
  have hnb : transferSpec.nb = 4 := by unfold PathSpec.nb; rw [transferSpec_base]; rfl
  have hnl' : transferSpec.nl = 2 := hnl
  have hatoms : ∀ j e, transferSpec.plan.base[j]? = some e →
      pubNat (pub.map (·.val w)) j = (e.eval { ctx, store := storeOf ctx s }).toNat := by
    intro j e he
    rw [transferSpec_base] at he
    match j, he with
    | 0, he => cases he; exact hvalue
    | 1, he => cases he; exact hcaller
    | 2, he => cases he; simpa only [eval_arg_zero] using hwad
    | 3, he => cases he; simpa only [eval_arg_zero] using hto
  have hreads : ∀ j, j < transferSpec.nl →
      (({ ctx, store := storeOf ctx s } : Env).store (Nat.toU256 (pubNat (pub.map (·.val w)) (transferSpec.nb + j)))).toNat =
        pubNat (pub.map (·.val w)) (transferSpec.nb + transferSpec.nl + j) := by
    intro j hj
    rw [hnb, hnl']
    rw [hnl'] at hj
    match j, hj with
    | 0, _ => exact hreadA
    | 1, _ => exact hreadB
  obtain ⟨_, hc⟩ := path_run_concl hw transferSpec (CondsCover.of_eq hcs) pub hlen hP { ctx, store := storeOf ctx s }
    (DefsHold.of_nil transferSpec_defs) hatoms hreads (CdsHold.of_nil transferSpec_cds _ _) (MemsHold.of_nil transferSpec_mems _ _)
      (ReqsHold.of_nil transferSpec_reqs _ _)
  have hch : ∀ i, linsVal w (chunk pub i) = pubNat (pub.map (·.val w)) i := linsVal_chunk w pub
  have hload : ∀ j, j < 2 → (transferSpec.plan.loads.getD j (.lit 0)).eval { ctx, store := storeOf ctx s } =
      Nat.toU256 (pubNat (pub.map (·.val w)) (4 + j)) := by
    intro j hj
    have hj' : j < transferSpec.plan.loads.length := by rw [hnl]; exact hj
    have hget : transferSpec.plan.loads[j]? = some (transferSpec.plan.loads.getD j (.lit 0)) := by
      rw [List.getElem?_eq_getElem hj', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    have := hc.keys _ _ _ (mkLoads_of_get (pub := pub) (ks := transferSpec.nb)
      (vs := transferSpec.nb + transferSpec.nl) hget)
    rw [hch, hnb] at this
    rw [this, toU256_toNat]
  exact ⟨hload 0 (by decide), hload 1 (by decide)⟩

set_option maxRecDepth 100000 in
/-- **A transfer with enough gas returns, and uses exactly its gas.** The hypotheses of
`transfer_of`, and: the block's rules are priced (`hpr`), net-metered with the stipend sentry
(`hnet`, `hsen`); the call is not static (`hstat`); the two balance slots differ (`hkeys`) and each
write key is its read key (`hw8`, `hw10`); each slot is unchanged since the transaction started
(`hoA`, `hoB`), nonzero (`hcA`, `hcB`) and written to another nonzero value (`hnA`, `hnB`, `hvA`,
`hvB`), all about the words' values `vs`; `pA` and `pB` are the prices of the first read of each slot at the frame's accessed set;
and the frame has at least `8,662 + pA + pB` gas (`hgas`). Then the run returns `1` with the two
writes, with exactly that much less gas and the refund counter unchanged.

Who discharges them: the rule and call facts are the block's and the transaction's; `hkeys`,
`hw8`, `hw10`, the nonzero and changed-value facts and `hgas` are what a transaction circuit
checks on its words; `hoA`, `hoB`, `hpA`, `hpB` say what the frame's transaction has touched
before this call (nothing, for a transaction that calls the token directly: then both reads
are cold unless its access list names the slots). -/
theorem transfer_of_gas {w : Nat → BitVec 64} (pub : List WWord) (hlen : pub.length = transferSpec.size)
    (vs : List (BitVec 64)) (hvs : pub.map (·.val w) = vs)
    (hP : ∀ env, PathHyp w env transferSpec pub → PathConcl w env transferSpec pub)
    (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes) (hargs : args.length = 64)
    (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hvalue : pubNat vs 0 = ctx.value.toNat)
    (hcaller : pubNat vs 1 = ctx.caller.toU256.toNat)
    (hwad : pubNat vs 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat)
    (hto : pubNat vs 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat)
    (hreadA : (storeOf ctx s (Nat.toU256 (pubNat vs 4))).toNat = pubNat vs 6)
    (hreadB : (storeOf ctx s (Nat.toU256 (pubNat vs 5))).toNat = pubNat vs 7)
    (hpr : Priced ctx.block.rules) (hnet : ctx.block.rules.sstore.netMetering = true)
    (hsen : ctx.block.rules.sstore.stipendSentry = true) (hstat : ctx.isStatic = false)
    (hkeys : Nat.toU256 (pubNat vs 5) ≠ Nat.toU256 (pubNat vs 4))
    (hw8 : pubNat vs 8 = pubNat vs 4) (hw10 : pubNat vs 10 = pubNat vs 5)
    (hoA : origOf ctx s (Nat.toU256 (pubNat vs 4)) = storeOf ctx s (Nat.toU256 (pubNat vs 4)))
    (hoB : origOf ctx s (Nat.toU256 (pubNat vs 5)) = storeOf ctx s (Nat.toU256 (pubNat vs 5)))
    (hcA : pubNat vs 6 ≠ 0) (hcB : pubNat vs 7 ≠ 0)
    (hnA : pubNat vs 9 ≠ pubNat vs 6) (hnB : pubNat vs 11 ≠ pubNat vs 7)
    (hvA : pubNat vs 9 ≠ 0) (hvB : pubNat vs 11 ≠ 0) (pA pB : Nat)
    (hpA : (if (gaugeOf ctx s).warm (Nat.toU256 (pubNat vs 4)) then 100 else 2100) = pA)
    (hpB : (if (gaugeOf ctx s).warm (Nat.toU256 (pubNat vs 5)) then 100 else 2100) = pB)
    (hgas : 8662 + pA + pB ≤ s.machine.gasLeft) :
    ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
      storeOf ctx e' = applyPairs
        [(Nat.toU256 (pubNat vs 8), Nat.toU256 (pubNat vs 9)),
         (Nat.toU256 (pubNat vs 10), Nat.toU256 (pubNat vs 11))] (storeOf ctx s) ∧
      e'.machine.gasLeft = s.machine.gasLeft - (8662 + pA + pB) ∧
      e'.substate.refund = s.substate.refund := by
  have hw : transferRel.walk transferDirs = some (transferPath.1, transferPath.2) := transfer_walk
  have hsp := transferPath_spine
  obtain ⟨hnl, hcs, houts, hwl, hleaf⟩ := transferSpec_shape
  have hnb : transferSpec.nb = 4 := by unfold PathSpec.nb; rw [transferSpec_base]; rfl
  have hnl' : transferSpec.nl = 2 := hnl
  have hatoms : ∀ j e, transferSpec.plan.base[j]? = some e →
      pubNat vs j = (e.eval { ctx, store := storeOf ctx s }).toNat := by
    intro j e he
    rw [transferSpec_base] at he
    match j, he with
    | 0, he => cases he; exact hvalue
    | 1, he => cases he; exact hcaller
    | 2, he => cases he; simpa only [eval_arg_zero] using hwad
    | 3, he => cases he; simpa only [eval_arg_zero] using hto
  have hreads : ∀ j, j < transferSpec.nl →
      (({ ctx, store := storeOf ctx s } : Env).store (Nat.toU256 (pubNat vs (transferSpec.nb + j)))).toNat =
        pubNat vs (transferSpec.nb + transferSpec.nl + j) := by
    intro j hj
    rw [hnb, hnl']
    rw [hnl'] at hj
    match j, hj with
    | 0, _ => exact hreadA
    | 1, _ => exact hreadB
  have hatoms' : ∀ j e, transferSpec.plan.base[j]? = some e →
      pubNat (pub.map (·.val w)) j = (e.eval { ctx, store := storeOf ctx s }).toNat := by rw [hvs]; exact hatoms
  have hreads' : ∀ j, j < transferSpec.nl →
      (({ ctx, store := storeOf ctx s } : Env).store (Nat.toU256 (pubNat (pub.map (·.val w)) (transferSpec.nb + j)))).toNat =
        pubNat (pub.map (·.val w)) (transferSpec.nb + transferSpec.nl + j) := by rw [hvs]; exact hreads
  obtain ⟨hrun, hc⟩ := path_run_concl hw transferSpec (CondsCover.of_eq hcs) pub hlen hP
    { ctx, store := storeOf ctx s } (DefsHold.of_nil transferSpec_defs) hatoms' hreads'
      (CdsHold.of_nil transferSpec_cds _ _) (MemsHold.of_nil transferSpec_mems _ _)
      (ReqsHold.of_nil transferSpec_reqs _ _)
  have hstmt := path_statement_of hw transferSpec (CondsCover.of_eq hcs) [.lit 1] houts hleaf pub hlen hP
    { ctx, store := storeOf ctx s } (DefsHold.of_nil transferSpec_defs) hatoms' hreads'
      (CdsHold.of_nil transferSpec_cds _ _) (MemsHold.of_nil transferSpec_mems _ _)
      (ReqsHold.of_nil transferSpec_reqs _ _) (strip s) rfl
  rw [hvs] at hstmt
  rw [transfer_rel ctx hcode args hargs hcd s hs hm]
  obtain ⟨wa, wb, hwr⟩ : ∃ a b, transferPath.2.writes = [a, b] := by
    match transferPath.2.writes, hwl with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  rw [hwr] at houts hsp
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hsp
  have hch : ∀ i, linsVal w (chunk pub i) = pubNat vs i := fun i => by rw [linsVal_chunk, hvs]
  have hload : ∀ j, j < 2 → (transferSpec.plan.loads.getD j (.lit 0)).eval { ctx, store := storeOf ctx s } =
      Nat.toU256 (pubNat vs (4 + j)) := by
    intro j hj
    have hj' : j < transferSpec.plan.loads.length := by rw [hnl]; exact hj
    have hget : transferSpec.plan.loads[j]? = some (transferSpec.plan.loads.getD j (.lit 0)) := by
      rw [List.getElem?_eq_getElem hj', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    have := hc.keys _ _ _ (mkLoads_of_get (pub := pub) (ks := transferSpec.nb)
      (vs := transferSpec.nb + transferSpec.nl) hget)
    rw [hch, hnb] at this
    rw [this, toU256_toNat]
  have hout : ∀ j e, transferSpec.outs[j]? = some e →
      e.eval { ctx, store := storeOf ctx s } = Nat.toU256 (pubNat vs (8 + j)) := by
    intro j e he
    have := hc.outs e _ (mkIns_of_get (pub := pub) (i := transferSpec.nb + 2 * transferSpec.nl) he)
    rw [hch, hnb, hnl'] at this
    rw [this, toU256_toNat]
  have hl0 : (transferSpec.plan.loads.getD 0 (.lit 0)).eval { ctx, store := storeOf ctx s } = Nat.toU256 (pubNat vs 4) :=
    hload 0 (by decide)
  have hl1 : (transferSpec.plan.loads.getD 1 (.lit 0)).eval { ctx, store := storeOf ctx s } = Nat.toU256 (pubNat vs 5) :=
    hload 1 (by decide)
  have ho0 : wa.1.eval { ctx, store := storeOf ctx s } = Nat.toU256 (pubNat vs 8) := hout 0 wa.1 (by rw [houts]; rfl)
  have ho1 : wa.2.eval { ctx, store := storeOf ctx s } = Nat.toU256 (pubNat vs 9) := hout 1 wa.2 (by rw [houts]; rfl)
  have ho2 : wb.1.eval { ctx, store := storeOf ctx s } = Nat.toU256 (pubNat vs 10) := hout 2 wb.1 (by rw [houts]; rfl)
  have ho3 : wb.2.eval { ctx, store := storeOf ctx s } = Nat.toU256 (pubNat vs 11) := hout 3 wb.2 (by rw [houts]; rfl)
  rw [hw8] at ho0
  rw [hw10] at ho2
  have z0 : (0 : U256).toNat = 0 := rfl
  have hcurA : (gaugeOf ctx s).cur (Nat.toU256 (pubNat vs 4)) ≠ 0 := by
    intro h0
    apply hcA
    rw [← hreadA, show storeOf ctx s (Nat.toU256 (pubNat vs 4)) = 0 from h0, z0]
  have hcurB : (gaugeOf ctx s).cur (Nat.toU256 (pubNat vs 5)) ≠ 0 := by
    intro h0
    apply hcB
    rw [← hreadB, show storeOf ctx s (Nat.toU256 (pubNat vs 5)) = 0 from h0, z0]
  have hnewA : Nat.toU256 (pubNat vs 9) ≠ (gaugeOf ctx s).cur (Nat.toU256 (pubNat vs 4)) := by
    intro h
    apply hnA
    rw [← hreadA, ← show (gaugeOf ctx s).cur (Nat.toU256 (pubNat vs 4)) = storeOf ctx s _ from rfl, ← h,
      U256.toNat_toU256_of_lt (pubNat_lt _ _)]
  have hnewB : Nat.toU256 (pubNat vs 11) ≠ (gaugeOf ctx s).cur (Nat.toU256 (pubNat vs 5)) := by
    intro h
    apply hnB
    rw [← hreadB, ← show (gaugeOf ctx s).cur (Nat.toU256 (pubNat vs 5)) = storeOf ctx s _ from rfl, ← h,
      U256.toNat_toU256_of_lt (pubNat_lt _ _)]
  have hvA' : Nat.toU256 (pubNat vs 9) ≠ 0 := by
    intro h
    apply hvA
    rw [← U256.toNat_toU256_of_lt (pubNat_lt vs 9), h, z0]
  have hvB' : Nat.toU256 (pubNat vs 11) ≠ 0 := by
    intro h
    apply hvB
    rw [← U256.toNat_toU256_of_lt (pubNat_lt vs 11), h, z0]
  have hgc : (gaugeOf ctx s).cur = storeOf ctx s := rfl
  have hoA' : origOf ctx s (Nat.toU256 (pubNat vs 4)) = (gaugeOf ctx s).cur (Nat.toU256 (pubNat vs 4)) := by
    rw [hgc]; exact hoA
  have hoB' : origOf ctx s (Nat.toU256 (pubNat vs 5)) = (gaugeOf ctx s).cur (Nat.toU256 (pubNat vs 5)) := by
    rw [hgc]; exact hoB
  obtain ⟨g', hmeter, hgg, hgr⟩ := meter_transfer_pattern hpr hnet hsen (origOf ctx s) { ctx, store := storeOf ctx s } hstat
    (transferSpec.plan.loads.getD 0 (.lit 0)) (transferSpec.plan.loads.getD 0 (.lit 0)) wa.1 wa.2
    (transferSpec.plan.loads.getD 1 (.lit 0)) wb.1 wb.2 484 191 16 107 16 1948 (gaugeOf ctx s)
    (Nat.toU256 (pubNat vs 4)) (Nat.toU256 (pubNat vs 5)) (Nat.toU256 (pubNat vs 9))
    (Nat.toU256 (pubNat vs 11)) hl0 hl0 ho0 ho1 hl1 ho2 ho3 hkeys hoA' hoB' hcurA hcurB hnewA hnewB hvA' hvB'
    pA pB (by rw [hpA]) (by rw [hpB]) (by show _ ≤ s.machine.gasLeft; omega)
  have hlf : transferPath.2.leaf.isSome = true := by rw [hleaf]; rfl
  have hm' : transferPath.2.meter ctx.block.rules (origOf ctx (strip s)) { ctx, store := storeOf ctx s } (gaugeOf ctx (strip s)) =
      some g' := by
    rw [meter_spine _ _ _ transferPath.2 hlf, hsp]; exact hmeter
  obtain ⟨e', hrun', hge, _⟩ := run_linear_metered { ctx, store := storeOf ctx s } hpr hstat transferPath.2 hleaf (strip s) hm'
  rcases hstmt with ⟨v, h⟩ | ⟨e1, h, hst⟩
  · rw [hrun, hrun'] at h
    cases h
  · have he : e' = e1 := by
      rw [hrun, hrun'] at h
      simp only [Ending.res] at h
      injection h
    subst he
    refine ⟨e', h, ?_, ?_, ?_⟩
    · rw [hst, hwl, hnb, hnl']
      rfl
    · show (gaugeOf ctx e').gas = _
      rw [hge, hgg]
      show s.machine.gasLeft - _ = _
      omega
    · show (gaugeOf ctx e').refund = _
      rw [hge, hgr]
      rfl

#assert_std_axioms transfer_slots transfer_of_gas

end Dreggference.Evm.Weth9
