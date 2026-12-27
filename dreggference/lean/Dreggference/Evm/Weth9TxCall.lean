-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxCallCircuit
import Dreggference.Evm.Weth9Gas
import Dreggference.Evm.Weth9TxRun

/-!
# WETH9's `transfer` as the first frame of `TxCallCircuit`

`frame : FrameCircuit` is the lifted path of WETH9's `transfer` (`Weth9.transferSpec`) on the
call's words: the value, the caller, and the two argument words (`to`, then `wad`) of the call
data `a9059cbb ‖ to ‖ wad`. Its rows check that each write key is the key read, that the two
balance slots differ, that each balance before and after is not zero and changes; it returns the
two slots with their words before and after, the gas 12,862 (8,662 and a cold read of each slot,
2,100) and refund 0.

`frame_sound` (the field `FrameCircuit.sound`): an accepted frame establishes `TxCall.FrameRuns`:
Jaune's `Frame.run` of the deployed WETH9 bytes on that call data, from a frame state whose two
slots hold the words before, finishes having written only the token's storage, with the two
words after written, exactly 12,862 gas less, the refund counter unchanged and one log appended:
`Transfer(caller, to & 2^160 − 1; wad)` (`logs`). The log is in closed form through
`TxCall.run_linear_logs` and the path's one log node (`transferPath_logShape`).

`weth9_root`: `TxCallCircuit.call_root` at this frame: for every state held by a trie with the
published root before and every EIP-1559 transaction calling the address that holds WETH9's
deployed bytes with `transfer` call data of the published words, the witness spells openings
(`CallOk`), and Jaune's `Transaction.run` succeeds with the published gas and a receipt with the
`Transfer` log, and a trie with the published root after holds the state after it; or two of the
byte strings the statement hashes have one Keccak-256 digest (`TxCallCircuit.callSeen`).
-/

namespace Dreggference.Evm.Weth9TxCall
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.Sym Dreggference.Evm.Weth9 Dreggference.Evm.TxCall Dreggference.Evm.TxCallCircuit
open Dreggference.Evm.TxWords Dreggference.Evm.TxPlainCircuit Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## The log -/

/-- `keccak256("Transfer(address,address,uint256)")`. -/
def transferTopic : Nat := 100389287136786176327247604509743168900146139575972864366142685224231313322991

/-- `2 ^ 160 − 1`, the address mask. -/
def mask160 : Nat := 1461501637330902918203684832716283019655932542975

/-- `transfer`'s log, from the target, the caller and the arguments `to`, `wad`. -/
def logs (t caller : Address) (_value : Nat) (args : List Nat) : List Log :=
  [⟨t, [Nat.toU256 transferTopic, caller.toU256, U256.and (Nat.toU256 mask160) (Nat.toU256 (args.getD 0 0))],
    (Nat.toU256 (args.getD 1 0)).toBytes⟩]

/-- The log nodes of a branch-free tree, as expressions. -/
def logShape : Tree → List (List Expr × Data)
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k => logShape k
  | .log ts d k => (ts, d) :: logShape k
  | _ => []

theorem logsOf_shape (env : Env) (t : Tree) :
    Tree.logsOf env t = (logShape t).map fun x => ⟨env.ctx.recipient, x.1.map (·.eval env), x.2.bytes env⟩ := by
  induction t with
  | charge _ k ih => simpa [Tree.logsOf, logShape] using ih
  | grow _ _ _ k ih => simpa [Tree.logsOf, logShape] using ih
  | sload _ k ih => simpa [Tree.logsOf, logShape] using ih
  | sstore _ _ k ih => simpa [Tree.logsOf, logShape] using ih
  | log ts d k ih => simp [Tree.logsOf, logShape, ih]
  | _ => simp [Tree.logsOf, logShape]

set_option maxRecDepth 100000 in
theorem transferPath_logShape : logShape transferPath.2 =
    [([.lit transferTopic, .env .caller, .op2 .and (.lit mask160) (.arg (.lit 0) 4)], .cons (.arg (.lit 0) 36) .nil)] := by
  decide +kernel

/-! ## Call data -/

/-- `transfer`'s selector. -/
def sel : List UInt8 := [0xa9, 0x05, 0x9c, 0xbb]

theorem slice_mid (p q r : Bytes) : Jaune.List.sliceD (p ++ q ++ r) p.length q.length 0 = q := by
  rw [sliceD_eq_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < q.length := by simpa using h1
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi]
    rw [List.getElem?_eq_getElem hi]; rfl

theorem arg_at (p q r : Bytes) (x : Nat) (hx : x < 2 ^ 256) (hq : q = (Nat.toU256 x).toBytes) (n : Nat)
    (hn : n = p.length) : (Bytes.toU256 (Jaune.List.sliceD (p ++ (q ++ r)) n 32 0)).toNat = x := by
  have hl : q.length = 32 := by rw [hq, U256.length_toBytes]
  subst hn
  rw [← List.append_assoc, ← hl, slice_mid, hq, U256.toU256_toBytes, U256.toNat_toU256_of_lt hx]

/-! ## The frame's rows -/

set_option maxRecDepth 100000 in
theorem transferSpec_size : transferSpec.size = 52 := by decide +kernel

/-- The path's words: the value, the caller, `wad`, `to` (in `transferSpec`'s order), then the
36 the prover chooses (keys, words read, words written, the returned word). -/
def exW (c v : List WWord) (as : List (List WWord)) (rest : WVec 36) : WVec transferSpec.size :=
  ⟨fit4 v ++ fit4 c ++ fit4 (as.getD 1 []) ++ fit4 (as.getD 0 []) ++ rest.words, by
    rw [transferSpec_size]; simp [fit4, rest.len_eq]⟩

def body (c v : List WWord) (as : List (List WWord)) : SlabM FrameW := do
  let rest ← allocPrivVec 36
  let _ ← pathBody transferSpec (exW c v as rest)
  eqW (Sym.chunk (exW c v as rest).words 8) (Sym.chunk (exW c v as rest).words 4)
  eqW (Sym.chunk (exW c v as rest).words 10) (Sym.chunk (exW c v as rest).words 5)
  neW (Sym.chunk (exW c v as rest).words 4) (Sym.chunk (exW c v as rest).words 5)
  neW (Sym.chunk (exW c v as rest).words 9) (Sym.chunk (exW c v as rest).words 6)
  neW (Sym.chunk (exW c v as rest).words 11) (Sym.chunk (exW c v as rest).words 7)
  neW (Sym.chunk (exW c v as rest).words 6) (constLins 0)
  neW (Sym.chunk (exW c v as rest).words 7) (constLins 0)
  neW (Sym.chunk (exW c v as rest).words 9) (constLins 0)
  neW (Sym.chunk (exW c v as rest).words 11) (constLins 0)
  return ⟨[(wseg (exW c v as rest).words 4, wseg (exW c v as rest).words 6, wseg (exW c v as rest).words 9),
    (wseg (exW c v as rest).words 5, wseg (exW c v as rest).words 7, wseg (exW c v as rest).words 11)],
    constLins 12862, constLins 0⟩

theorem body_noPub (c v : List WWord) (as : List (List WWord)) : NoPub (body c v as) := by
  unfold body
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (pathBody_noPub _ _) fun _ => ?_
  refine NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine NoPub.bind (neW_noPub _ _) fun _ => ?_
  exact NoPub.pure _

theorem toU256_ne {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : a ≠ b) : Nat.toU256 a ≠ Nat.toU256 b :=
  fun e => h (by rw [← U256.toNat_toU256_of_lt ha, e, U256.toNat_toU256_of_lt hb])

/-- The path's log, read in an environment whose call data holds `to` and `wad`. -/
theorem transfer_log_eval (env : Env) (t caller : Address) (v to wad : Nat) (hrec : env.ctx.recipient = t)
    (hcl : env.ctx.caller = caller)
    (h4 : Bytes.toU256 (env.ctx.calldata.sliceD 4 32 0) = Nat.toU256 to)
    (h36 : Bytes.toU256 (env.ctx.calldata.sliceD 36 32 0) = Nat.toU256 wad) :
    (logShape transferPath.2).map (fun x => (⟨env.ctx.recipient, x.1.map (·.eval env), x.2.bytes env⟩ : Log)) =
      logs t caller v [to, wad] := by
  rw [transferPath_logShape]
  simp only [List.map_cons, List.map_nil, Expr.eval, EnvOp.read, Op2.fn, Data.bytes, List.append_nil,
    toU256_zero_toNat, Nat.zero_add, h4, h36,
    hrec, hcl, logs, List.getD_cons_zero, List.getD_cons_succ]

set_option maxRecDepth 100000 in
/-- The two transfer accesses in `body` use segments 4,6,9 and 5,7,11 of
the thirteen-word path. Each segment has all four limbs. -/
theorem transfer_accs_ok (ex : WVec transferSpec.size) :
    AccsOk [(wseg ex.words 4, wseg ex.words 6, wseg ex.words 9),
            (wseg ex.words 5, wseg ex.words 7, wseg ex.words 11)] := by
  have len : ex.words.length = 52 := ex.len_eq.trans transferSpec_size
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact ⟨wseg_length _ _ (by omega), wseg_length _ _ (by omega),
    wseg_length _ _ (by omega)⟩

set_option maxRecDepth 100000 in
/-- **An accepted WETH9 `transfer` frame establishes `FrameRuns`.** -/
theorem body_sound (w : Nat → BitVec 64) (c v : List WWord) (as : List (List WWord))
    (hc : c.length = 4) (hv : v.length = 4) (has : as.length = 2) (hae : ∀ a ∈ as, a.length = 4) :
    SlabSound w (body c v as) (fun o => o.Ok 2 ∧ ∀ t caller : Address, caller.toNat = lv w c →
      FrameRuns t code (calldataOf sel (as.map (lv w))) caller (Nat.toU256 (lv w v)) (readsV (accV w o.accs))
        ⟨writesV (accV w o.accs), linsVal w o.gas, linsVal w o.refund, logs t caller (lv w v) (as.map (lv w))⟩) := by
  obtain ⟨a0, a1, rfl⟩ : ∃ a0 a1, as = [a0, a1] := by
    match as, has with
    | [a0, a1], _ => exact ⟨a0, a1, rfl⟩
  have ha0 := hae a0 (by simp)
  have ha1 := hae a1 (by simp)
  unfold body
  apply (allocPrivVec_sound w _).step; intro rest _
  apply (SlabSound.forall_imp fun env hyp =>
    lowerPath_body_sound w transferSpec (exW c v [a0, a1] rest) env hyp).step
  intro _ hP
  generalize hEx : exW c v [a0, a1] rest = ex at hP ⊢
  have hexl : ex.words.length = 52 := by rw [← hEx]; simp [exW, fit4, rest.len_eq]
  have hc4 : ∀ i, i < 13 → (Sym.chunk ex.words i).length = 4 := fun i hi => Sym.chunk_length _ _ (by omega)
  have hvs : ∀ i, linsVal w (Sym.chunk ex.words i) = pubNat (ex.words.map (·.val w)) i := Sym.linsVal_chunk w _
  apply (eqW_sound w _ _ (by rw [hc4 8 (by decide), hc4 4 (by decide)])).step; intro _ h84
  apply (eqW_sound w _ _ (by rw [hc4 10 (by decide), hc4 5 (by decide)])).step; intro _ h105
  apply (neW_sound w _ _ (by rw [hc4 4 (by decide), hc4 5 (by decide)])).step; intro _ h45
  apply (neW_sound w _ _ (by rw [hc4 9 (by decide), hc4 6 (by decide)])).step; intro _ h96
  apply (neW_sound w _ _ (by rw [hc4 11 (by decide), hc4 7 (by decide)])).step; intro _ h117
  apply (neW_sound w _ _ (by rw [hc4 6 (by decide)]; rfl)).step; intro _ h60
  apply (neW_sound w _ _ (by rw [hc4 7 (by decide)]; rfl)).step; intro _ h70
  apply (neW_sound w _ _ (by rw [hc4 9 (by decide)]; rfl)).step; intro _ h90
  refine (neW_sound w _ _ (by rw [hc4 11 (by decide)]; rfl)).step fun _ h110 => SlabSound.pure w _ ⟨?_, ?_⟩
  · exact ⟨rfl, transfer_accs_ok ex, rfl, rfl⟩
  intro t caller hcl ctx s hrec hcode hcd hcaller hval hstat hpr hnet hsen hstk hmem horig hwarm hreads hgas
  -- the words
  generalize hvsDef : ex.words.map (·.val w) = vs at hvs
  rw [linsVal_constLins w 0 (by decide)] at h60 h70 h90 h110
  rw [hvs, hvs] at h84 h105 h45 h96 h117
  rw [hvs] at h60 h70 h90 h110
  have hw0 : wseg ex.words 0 = fit4 v := by rw [← hEx]; rfl
  have hw1 : wseg ex.words 1 = fit4 c := by rw [← hEx]; rfl
  have hw2 : wseg ex.words 2 = fit4 a1 := by rw [← hEx]; rfl
  have hw3 : wseg ex.words 3 = fit4 a0 := by rw [← hEx]; rfl
  have hlv : ∀ i, lv w (wseg ex.words i) = pubNat vs i := fun i => by rw [lv_wseg, hvsDef]
  have hv0 : pubNat vs 0 = lv w v := by rw [← hlv, hw0, fit4_eq _ hv]
  have hv1 : pubNat vs 1 = lv w c := by rw [← hlv, hw1, fit4_eq _ hc]
  have hv2 : pubNat vs 2 = lv w a1 := by rw [← hlv, hw2, fit4_eq _ ha1]
  have hv3 : pubNat vs 3 = lv w a0 := by rw [← hlv, hw3, fit4_eq _ ha0]
  have hlt : ∀ i, pubNat vs i < 2 ^ 256 := pubNat_lt vs
  -- the call data
  have hcd' : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++
      ((Nat.toU256 (lv w a0)).toBytes ++ (Nat.toU256 (lv w a1)).toBytes) := by
    rw [hcd]; simp [calldataOf, sel]
  have hargs : ((Nat.toU256 (lv w a0)).toBytes ++ (Nat.toU256 (lv w a1)).toBytes).length = 64 := by
    simp [U256.length_toBytes]
  have hto : pubNat vs 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat := by
    rw [hcd', arg_at [0xa9, 0x05, 0x9c, 0xbb] _ _ (lv w a0) (lv_lt w _ ha0) rfl 4 rfl, hv3]
  have hwad : pubNat vs 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat := by
    rw [hcd', show ([0xa9, 0x05, 0x9c, 0xbb] ++ ((Nat.toU256 (lv w a0)).toBytes ++ (Nat.toU256 (lv w a1)).toBytes) : Bytes) =
      ([0xa9, 0x05, 0x9c, 0xbb] ++ (Nat.toU256 (lv w a0)).toBytes) ++ ((Nat.toU256 (lv w a1)).toBytes ++ []) by simp,
      arg_at _ _ _ (lv w a1) (lv_lt w _ ha1) rfl 36 (by simp [U256.length_toBytes]), hv2]
  have hvalue : pubNat vs 0 = ctx.value.toNat := by rw [hval, hv0, U256.toNat_toU256_of_lt (lv_lt w _ hv)]
  have hcallerW : pubNat vs 1 = ctx.caller.toU256.toNat := by
    rw [hcaller, StateHolds.addr_toU256_toNat, hv1, hcl]
  -- the reads
  have hrd : ∀ i j, (Nat.toU256 (lv w (wseg ex.words i)), Nat.toU256 (lv w (wseg ex.words j))) ∈
      readsV (accV w [(wseg ex.words 4, wseg ex.words 6, wseg ex.words 9),
        (wseg ex.words 5, wseg ex.words 7, wseg ex.words 11)]) →
      (storeOf ctx s (Nat.toU256 (pubNat vs i))).toNat = pubNat vs j := by
    intro i j hm
    have := hreads _ hm
    rw [hlv, hlv] at this
    rw [this, U256.toNat_toU256_of_lt (hlt j)]
  have hreadA := hrd 4 6 (by simp [readsV, accV])
  have hreadB := hrd 5 7 (by simp [readsV, accV])
  have hkeys : Nat.toU256 (pubNat vs 5) ≠ Nat.toU256 (pubNat vs 4) := toU256_ne (hlt 5) (hlt 4) (Ne.symm h45)
  have hgas' : 8662 + 2100 + 2100 ≤ s.machine.gasLeft := by
    have := hgas; simp only [linsVal_constLins w _ (by decide : 12862 < 2 ^ 64)] at this; omega
  have hhP : ∀ env, PathHyp w env transferSpec ex.words → PathConcl w env transferSpec ex.words := hP
  obtain ⟨e', hres, hst, hgl, hrf⟩ := transfer_of_gas ex.words (by rw [hexl, transferSpec_size]) vs hvsDef hhP
    ctx hcode _ hargs hcd' s hstk hmem hvalue hcallerW hwad hto hreadA hreadB hpr hnet hsen hstat hkeys
    h84 h105 (horig _) (horig _) h60 h70 h96 h117 h90 h110 2100 2100
    (by rw [hwarm]; rfl) (by rw [hwarm]; rfl) hgas'
  obtain ⟨E, hrun, hE⟩ := Res.of_finished hres
  refine ⟨_, E, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · -- writes only the token's storage
    have h1 := transfer_run ctx hcode _ hargs hcd' s hstk hmem
    rw [h1] at hres
    have h2 := Tree.run_finished_writesOnlyStorage _ _ _ _ _ hres (Tree.callFree_of_closed transfer_lift.2)
    rw [← hE] at h2
    have h3 := writesOnlyStorage_strip.mp (writesOnlyStorage_strip_left.mp h2)
    rw [show ({ ctx, store := storeOf ctx s } : Env).ctx.recipient = t from hrec] at h3
    exact h3
  · -- the storage after
    have : storeOf ctx E = storeOf ctx e' := by rw [← hE]; rfl
    rw [this, hst, h84, h105]
    simp only [writesV, accV, List.map_cons, List.map_nil, hlv]
  · have : E.machine.gasLeft = e'.machine.gasLeft := by rw [← hE]; rfl
    rw [this, hgl, linsVal_constLins w _ (by decide)]
  · have : E.substate.refund = e'.substate.refund := by rw [← hE]; rfl
    rw [this, hrf, linsVal_constLins w 0 (by decide)]; simp
  · -- the log
    have hw := transfer_walk
    obtain ⟨_, hcs, _, _, hleaf⟩ := transferSpec_shape
    have hnb : transferSpec.nb = 4 := by unfold PathSpec.nb; rw [transferSpec_base]; rfl
    have hnl' : transferSpec.nl = 2 := transferSpec_shape.1
    obtain ⟨hpath, _⟩ := path_run_concl hw transferSpec (CondsCover.of_eq hcs) ex.words
      (by rw [hexl, transferSpec_size]) hhP { ctx, store := storeOf ctx s } (DefsHold.of_nil transferSpec_defs)
      (fun j e he => by
        rw [hvsDef]
        rw [transferSpec_base] at he
        match j, he with
        | 0, he => cases he; exact hvalue
        | 1, he => cases he; exact hcallerW
        | 2, he => cases he; simpa only [eval_arg_zero] using hwad
        | 3, he => cases he; simpa only [eval_arg_zero] using hto)
      (fun j hj => by
        rw [hvsDef, hnb, hnl']
        rw [hnl'] at hj
        match j, hj with
        | 0, _ => exact hreadA
        | 1, _ => exact hreadB)
      (CdsHold.of_nil transferSpec_cds _ _) (MemsHold.of_nil transferSpec_mems _ _)
      (ReqsHold.of_nil transferSpec_reqs _ _)
    have hrel := transfer_rel ctx hcode _ hargs hcd' s hstk hmem
    have hp : transferPath.2.run { ctx, store := storeOf ctx s } (strip s) = Ending.res .ret (Nat.toU256 1).toBytes e' :=
      (hpath (strip s)).symm.trans (hrel.symm.trans hres)
    have hl := run_linear_logs _ transferPath.2 hleaf (strip s) _ e' hp
    have : E.substate.logs = e'.substate.logs := by rw [← hE]; rfl
    have h4 : Bytes.toU256 (ctx.calldata.sliceD 4 32 0) = Nat.toU256 (lv w a0) := by
      rw [← toU256_toNat (Bytes.toU256 _), ← hto, hv3]
    have h36 : Bytes.toU256 (ctx.calldata.sliceD 36 32 0) = Nat.toU256 (lv w a1) := by
      rw [← toU256_toNat (Bytes.toU256 _), ← hwad, hv2]
    rw [this, hl, logsOf_shape, transfer_log_eval { ctx, store := storeOf ctx s } t caller (lv w v) _ _ hrec
      hcaller h4 h36]
    rfl

#assert_std_axioms body_sound

/-- **WETH9's `transfer` as a frame circuit.** -/
def frame : FrameCircuit where
  code := code
  code_ne := Weth9TxRun.code_size_ne
  code_nd := Weth9TxRun.code_not_delegation
  sel := sel
  nargs := 2
  nacc := 2
  logs := logs
  body := body
  noPub := body_noPub
  sound := body_sound


/-! ## The transaction -/

/-- **A WETH9 `transfer` transaction between two state roots, as Jaune runs it.**
`TxCallCircuit.call_root` at `frame`: for every Jaune `State` held by a trie with the published
root before and every EIP-1559 transaction to `t` with no access list whose call data is
`a9059cbb ‖ to ‖ wad` (public words 12 and 13) and whose other fields and signature are the
published words and sender, on Prague through BPO2: the witness spells openings `z` (`callWit`; `CallOk`),
and either two of the byte strings `callSeen` lists (the openings' nodes, the state trie's, the
three addresses, WETH9's code, the state's addresses and codes, the two balance slots, the token's
storage trie and slots) have one Keccak-256 digest, or `Transaction.run` succeeds with the
published gas used, adds it to the block output's gas counters, writes a receipt with status 1 and
the one log `Transfer(sender, to & 2^160 − 1; wad)`, and a trie with the published root after holds
the state after it.

Who discharges the hypotheses: as `call_root`; the target holding WETH9's deployed bytes is part
of the conclusion's premise through the target's account piece (its code hash is Keccak-256 of
`Weth9.code`, a constant of the circuit). -/
theorem weth9_root (S : TxShape) (hS : S.ok frame = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (callCircuit frame S).Sat pubIo w)
    {block : BlockContext} {state : State} {bout : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
    {snd t : Address} {prio maxFee : Nat}
    (hfork : CallFork block.fork)
    (htype : tx.type = .eip1559 block.chainId prio maxFee (some t) [])
    (hdata : tx.data = sel ++ (Nat.toU256 (pubNat pubIo 12)).toBytes ++ (Nat.toU256 (pubNat pubIo 13)).toBytes)
    (hrec : recoverSender block.chainId tx = .ok snd)
    (hblock : tx.gasLimit ≤ block.gasLimit - bout.blockGasUsed)
    (hs : pubNat pubIo 2 = snd.toNat) (ht : pubNat pubIo 3 = t.toNat)
    (hcb : pubNat pubIo 4 = block.coinbase.toNat) (hval : pubNat pubIo 5 = tx.value)
    (hF : pubNat pubIo 6 = maxFee) (hP : pubNat pubIo 7 = prio)
    (hB : pubNat pubIo 8 = block.baseFeePerGas) (hN : pubNat pubIo 9 = tx.nonce.toNat)
    (hG : pubNat pubIo 10 = tx.gasLimit)
    (T : Node) (hT : StateHolds.Holds T state) (hroot : rootOf T = pubBytes pubIo 0) :
    ∃ z, z = callWit frame S w pubIo ∧ CallOk frame S pubIo z ∧
      (Clash (callSeen z T state snd t block.coinbase frame.code) ∨
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement.gasUsed = pubNat pubIo 11 ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + pubNat pubIo 11)
        [⟨t, [Nat.toU256 transferTopic, snd.toU256, U256.and (Nat.toU256 mask160) (Nat.toU256 (pubNat pubIo 12))],
          (Nat.toU256 (pubNat pubIo 13)).toBytes⟩] ∧
      out'.blockGasUsed = bout.blockGasUsed + pubNat pubIo 11 ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + pubNat pubIo 11 ∧
      ∃ U, StateHolds.Holds U r.state ∧ rootOf U = pubBytes pubIo 1) :=
  call_root frame S hS hsat hfork htype (by rw [hdata]; simp [calldataOf, pa, frame, List.range_succ]) hrec hblock hs ht hcb hval
    hF hP hB hN hG T hT hroot

#assert_std_axioms weth9_root

/-! ## The anvil transaction

The transaction anvil recorded (`TxEnvelope.sampleTx`, `dreggference/fixtures/evm/weth9-transfer-anvil.json`):
its call data is `calldataOf sel [to, wad]` of its two argument words; the intrinsic gas and floor
of that shape's zero bytes are Jaune's; and the gas this circuit publishes,
`gasUsedOf ig fl 12862 0`, is the 34,494 of its receipt (`Weth9TxRun`'s `#guard` runs it). -/

/-- The zero-byte pattern of a word's 32 bytes. -/
def zpOf (x : Nat) : List Bool := (Nat.toU256 x).toBytes.map (· == 0)

#guard
  let to := (Bytes.toU256 (TxEnvelope.sampleTx.data.sliceD 4 32 0)).toNat
  let wad := (Bytes.toU256 (TxEnvelope.sampleTx.data.sliceD 36 32 0)).toNat
  TxEnvelope.sampleTx.data == calldataOf sel [to, wad] &&
    Transaction.intrinsicGas TxEnvelope.sampleBlock.rules TxEnvelope.sampleTx 0 ==
      (igOf sel [zpOf to, zpOf wad], flOf sel [zpOf to, zpOf wad]) &&
    gasUsedOf (igOf sel [zpOf to, zpOf wad]) (flOf sel [zpOf to, zpOf wad]) 12862 0 == 34494

end Dreggference.Evm.Weth9TxCall
