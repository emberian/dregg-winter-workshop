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


set_option maxRecDepth 100000 in
/-- **A transfer with enough gas returns, and uses exactly its gas.** The hypotheses of
`transfer_of`, and: the block's rules are priced (`hpr`), net-metered with the stipend sentry
(`hnet`, `hsen`); the call is not static (`hstat`); the two balance slots differ (`hkeys`) and each
write key is its read key (`hw8`, `hw10`); each slot is unchanged since the transaction started
(`hoA`, `hoB`), nonzero (`hcA`, `hcB`) and written to another nonzero value (`hnA`, `hnB`, `hvA`,
`hvB`); `pA` and `pB` are the prices of the first read of each slot at the frame's accessed set;
and the frame has at least `8,662 + pA + pB` gas (`hgas`). Then the run returns `1` with the two
writes, with exactly that much less gas and the refund counter unchanged.

Who discharges them: the rule and call facts are the block's and the transaction's; `hkeys`,
`hw8`, `hw10`, the nonzero and changed-value facts and `hgas` are what a transaction circuit
checks on its words; `hoA`, `hoB`, `hpA`, `hpB` say what the frame's transaction has touched
before this call (nothing, for a transaction that calls the token directly: then both reads
are cold unless its access list names the slots). -/
theorem transfer_of_gas {w : Nat → BitVec 64} (pub : List WWord) (hlen : pub.length = transferSpec.size)
    (hP : ∀ env, PathHyp w env transferSpec pub → PathConcl w env transferSpec pub)
    (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes) (hargs : args.length = 64)
    (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hvalue : pubNat (pub.map (·.val w)) 0 = ctx.value.toNat)
    (hcaller : pubNat (pub.map (·.val w)) 1 = ctx.caller.toU256.toNat)
    (hwad : pubNat (pub.map (·.val w)) 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat)
    (hto : pubNat (pub.map (·.val w)) 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat)
    (hreadA : (storeOf ctx s (Nat.toU256 (pubNat (pub.map (·.val w)) 4))).toNat = pubNat (pub.map (·.val w)) 6)
    (hreadB : (storeOf ctx s (Nat.toU256 (pubNat (pub.map (·.val w)) 5))).toNat = pubNat (pub.map (·.val w)) 7)
    (hpr : Priced ctx.block.rules) (hnet : ctx.block.rules.sstore.netMetering = true)
    (hsen : ctx.block.rules.sstore.stipendSentry = true) (hstat : ctx.isStatic = false)
    (hkeys : Nat.toU256 (pubNat (pub.map (·.val w)) 5) ≠ Nat.toU256 (pubNat (pub.map (·.val w)) 4))
    (hw8 : pubNat (pub.map (·.val w)) 8 = pubNat (pub.map (·.val w)) 4) (hw10 : pubNat (pub.map (·.val w)) 10 = pubNat (pub.map (·.val w)) 5)
    (hoA : origOf ctx s (Nat.toU256 (pubNat (pub.map (·.val w)) 4)) = storeOf ctx s (Nat.toU256 (pubNat (pub.map (·.val w)) 4)))
    (hoB : origOf ctx s (Nat.toU256 (pubNat (pub.map (·.val w)) 5)) = storeOf ctx s (Nat.toU256 (pubNat (pub.map (·.val w)) 5)))
    (hcA : pubNat (pub.map (·.val w)) 6 ≠ 0) (hcB : pubNat (pub.map (·.val w)) 7 ≠ 0)
    (hnA : pubNat (pub.map (·.val w)) 9 ≠ pubNat (pub.map (·.val w)) 6) (hnB : pubNat (pub.map (·.val w)) 11 ≠ pubNat (pub.map (·.val w)) 7)
    (hvA : pubNat (pub.map (·.val w)) 9 ≠ 0) (hvB : pubNat (pub.map (·.val w)) 11 ≠ 0) (pA pB : Nat)
    (hpA : (if (gaugeOf ctx s).warm (Nat.toU256 (pubNat (pub.map (·.val w)) 4)) then 100 else 2100) = pA)
    (hpB : (if (gaugeOf ctx s).warm (Nat.toU256 (pubNat (pub.map (·.val w)) 5)) then 100 else 2100) = pB)
    (hgas : 8662 + pA + pB ≤ s.machine.gasLeft) :
    ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
      storeOf ctx e' = applyPairs
        [(Nat.toU256 (pubNat (pub.map (·.val w)) 8), Nat.toU256 (pubNat (pub.map (·.val w)) 9)),
         (Nat.toU256 (pubNat (pub.map (·.val w)) 10), Nat.toU256 (pubNat (pub.map (·.val w)) 11))] (storeOf ctx s) ∧
      e'.machine.gasLeft = s.machine.gasLeft - (8662 + pA + pB) ∧
      e'.substate.refund = s.substate.refund := by
  have hw := transfer_walk
  have hsh := transferSpec_shape
  have hsp := transferPath_spine
  generalize transferPath = p at hw hsh hsp
  obtain ⟨cs, t'⟩ := p
  obtain ⟨hnl, hcs, houts, hwl, hleaf⟩ := hsh
  simp only at hsp hw hcs houts hwl hleaf
  have hnb : transferSpec.nb = 4 := by unfold PathSpec.nb; rw [transferSpec_base]; rfl
  have hnl' : transferSpec.nl = 2 := hnl
  have hatoms : ∀ j e, transferSpec.plan.base[j]? = some e →
      pubNat (pub.map (·.val w)) j = (e.eval ⟨ctx, storeOf ctx s⟩).toNat := by
    intro j e he
    rw [transferSpec_base] at he
    match j, he with
    | 0, he => cases he; exact hvalue
    | 1, he => cases he; exact hcaller
    | 2, he => cases he; exact hwad
    | 3, he => cases he; exact hto
  have hreads : ∀ j, j < transferSpec.nl →
      ((⟨ctx, storeOf ctx s⟩ : Env).store (Nat.toU256 (pubNat (pub.map (·.val w)) (transferSpec.nb + j)))).toNat =
        pubNat (pub.map (·.val w)) (transferSpec.nb + transferSpec.nl + j) := by
    intro j hj
    rw [hnb, hnl']
    rw [hnl'] at hj
    match j, hj with
    | 0, _ => exact hreadA
    | 1, _ => exact hreadB
  obtain ⟨hrun, hc⟩ := path_run_concl hw transferSpec hcs pub hlen hP ⟨ctx, storeOf ctx s⟩ hatoms hreads
  have hstmt := path_statement_of hw transferSpec hcs [.lit 1] houts hleaf pub hlen hP
    ⟨ctx, storeOf ctx s⟩ hatoms hreads (strip s) rfl
  rw [transfer_rel ctx hcode args hargs hcd s hs hm]
  obtain ⟨wa, wb, hwr⟩ : ∃ a b, t'.writes = [a, b] := by
    match t'.writes, hwl with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  rw [hwr] at houts hsp
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hsp
  have hch : ∀ i, linsVal w (chunk pub i) = pubNat (pub.map (·.val w)) i := linsVal_chunk w pub
  have hload : ∀ j, j < 2 → (transferSpec.plan.loads.getD j (.lit 0)).eval ⟨ctx, storeOf ctx s⟩ =
      Nat.toU256 (pubNat (pub.map (·.val w)) (4 + j)) := by
    intro j hj
    have hget : transferSpec.plan.loads[j]? = some (transferSpec.plan.loads.getD j (.lit 0)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have := hc.keys _ _ _ (mkLoads_of_get (pub := pub) (ks := transferSpec.nb)
      (vs := transferSpec.nb + transferSpec.nl) hget)
    rw [hch, hnb] at this
    rw [this, toU256_toNat]
  have hout : ∀ j e, transferSpec.outs[j]? = some e →
      e.eval ⟨ctx, storeOf ctx s⟩ = Nat.toU256 (pubNat (pub.map (·.val w)) (8 + j)) := by
    intro j e he
    have := hc.outs e _ (mkIns_of_get (pub := pub) (i := transferSpec.nb + 2 * transferSpec.nl) he)
    rw [hch, hnb, hnl'] at this
    rw [this, toU256_toNat]
  have hl0 : (transferSpec.plan.loads.getD 0 (.lit 0)).eval ⟨ctx, storeOf ctx s⟩ = Nat.toU256 (pubNat (pub.map (·.val w)) 4) :=
    hload 0 (by decide)
  have hl1 : (transferSpec.plan.loads.getD 1 (.lit 0)).eval ⟨ctx, storeOf ctx s⟩ = Nat.toU256 (pubNat (pub.map (·.val w)) 5) :=
    hload 1 (by decide)
  have ho0 : wa.1.eval ⟨ctx, storeOf ctx s⟩ = Nat.toU256 (pubNat (pub.map (·.val w)) 8) := hout 0 wa.1 (by rw [houts]; rfl)
  have ho1 : wa.2.eval ⟨ctx, storeOf ctx s⟩ = Nat.toU256 (pubNat (pub.map (·.val w)) 9) := hout 1 wa.2 (by rw [houts]; rfl)
  have ho2 : wb.1.eval ⟨ctx, storeOf ctx s⟩ = Nat.toU256 (pubNat (pub.map (·.val w)) 10) := hout 2 wb.1 (by rw [houts]; rfl)
  have ho3 : wb.2.eval ⟨ctx, storeOf ctx s⟩ = Nat.toU256 (pubNat (pub.map (·.val w)) 11) := hout 3 wb.2 (by rw [houts]; rfl)
  rw [hw8] at ho0
  rw [hw10] at ho2
  have z0 : (0 : U256).toNat = 0 := rfl
  have hcurA : (gaugeOf ctx s).cur (Nat.toU256 (pubNat (pub.map (·.val w)) 4)) ≠ 0 := by
    intro h0
    apply hcA
    rw [← hreadA, show storeOf ctx s (Nat.toU256 (pubNat (pub.map (·.val w)) 4)) = 0 from h0, z0]
  have hcurB : (gaugeOf ctx s).cur (Nat.toU256 (pubNat (pub.map (·.val w)) 5)) ≠ 0 := by
    intro h0
    apply hcB
    rw [← hreadB, show storeOf ctx s (Nat.toU256 (pubNat (pub.map (·.val w)) 5)) = 0 from h0, z0]
  have hnewA : Nat.toU256 (pubNat (pub.map (·.val w)) 9) ≠ (gaugeOf ctx s).cur (Nat.toU256 (pubNat (pub.map (·.val w)) 4)) := by
    intro h
    apply hnA
    rw [← hreadA, ← show (gaugeOf ctx s).cur (Nat.toU256 (pubNat (pub.map (·.val w)) 4)) = storeOf ctx s _ from rfl, ← h,
      U256.toNat_toU256_of_lt (pubNat_lt _ _)]
  have hnewB : Nat.toU256 (pubNat (pub.map (·.val w)) 11) ≠ (gaugeOf ctx s).cur (Nat.toU256 (pubNat (pub.map (·.val w)) 5)) := by
    intro h
    apply hnB
    rw [← hreadB, ← show (gaugeOf ctx s).cur (Nat.toU256 (pubNat (pub.map (·.val w)) 5)) = storeOf ctx s _ from rfl, ← h,
      U256.toNat_toU256_of_lt (pubNat_lt _ _)]
  have hvA' : Nat.toU256 (pubNat (pub.map (·.val w)) 9) ≠ 0 := by
    intro h
    apply hvA
    rw [← U256.toNat_toU256_of_lt (pubNat_lt (pub.map (·.val w)) 9), h, z0]
  have hvB' : Nat.toU256 (pubNat (pub.map (·.val w)) 11) ≠ 0 := by
    intro h
    apply hvB
    rw [← U256.toNat_toU256_of_lt (pubNat_lt (pub.map (·.val w)) 11), h, z0]
  obtain ⟨g', hmeter, hgg, hgr⟩ := meter_transfer_pattern hpr hnet hsen (origOf ctx s) ⟨ctx, storeOf ctx s⟩
    _ _ _ _ _ _ _ 484 191 16 107 16 1948 (gaugeOf ctx s)
    (Nat.toU256 (pubNat (pub.map (·.val w)) 4)) (Nat.toU256 (pubNat (pub.map (·.val w)) 5)) (Nat.toU256 (pubNat (pub.map (·.val w)) 9))
    (Nat.toU256 (pubNat (pub.map (·.val w)) 11)) hl0 hl0 ho0 ho1 hl1 ho2 ho3 hkeys hoA hoB hcurA hcurB hnewA hnewB hvA' hvB'
    pA pB hpA hpB (by show _ ≤ s.machine.gasLeft; omega)
  have hlf : t'.leaf.isSome = true := by rw [hleaf]; rfl
  have hm' : t'.meter ctx.block.rules (origOf ctx (strip s)) ⟨ctx, storeOf ctx s⟩ (gaugeOf ctx (strip s)) =
      some g' := by
    rw [meter_spine _ _ _ t' hlf, hsp]; exact hmeter
  obtain ⟨e', hrun', hge, _⟩ := run_linear_metered ⟨ctx, storeOf ctx s⟩ hpr hstat t' hleaf (strip s) hm'
  rcases hstmt with h | ⟨e1, h, hst⟩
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

#assert_std_axioms transfer_of_gas

end Dreggference.Evm.Weth9
