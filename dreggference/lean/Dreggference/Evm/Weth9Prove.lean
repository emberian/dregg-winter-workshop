-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Relation
import Dreggference.Evm.LowerStatement
import PanZk.Keccak.KeccakCall

/-!
# The circuits of WETH9's `transfer`, `approve` and `transferFrom` paths

`specOf` plans one path of a lifted relation: its conditions, its atoms, its entry reads, its
writes and its leaf's data words, planned by `Expr.plan`; `lowerPath` builds it.

* `transferCircuit` is the path of `transferRel` that passes both checks (no value sent;
  balance at least the amount). `transfer_proved`: an accepted proof pins the deployed bytes'
  run to returning `1` with the two balance writes.
* `valueRevertCircuit` is the path on which a call sends value. It is the same circuit for
  `transfer`, `approve` and `transferFrom` (`valueRevertSpec_transfer` and its two siblings).
  `transferValueRevert_proved`, `approveValueRevert_proved`, `transferFromValueRevert_proved`:
  an accepted proof pins the run to reverting with no data and no storage change.
* `transferBalanceRevertCircuit`, `transferFromBalanceRevertCircuit`: no value sent, and the
  sender's balance is below the amount. `transferFromAllowanceRevertCircuit`: no value, the
  balance suffices, the sender is not the caller, and the caller's allowance is neither the
  maximum word nor at least the amount. Each `*_proved` pins the run to reverting with no data
  and no storage change.

`transferFromRel` has one more reverting path, `[true, true, true, false, false]`: it takes
`eq(src, caller)` both ways, so no call takes it and it has no circuit.

A reverted frame's state is the one at its `REVERT`; Jaune's settlement keeps only the output,
gas and trail of a reverted frame, so the caller continues from the world it had before the
call. For these paths that state also holds the entry storage, because they write nothing.
-/

namespace Dreggference.Evm.Weth9
open Jaune Dreggference.Evm.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl
set_option autoImplicit false

/-! ## The successful transfer -/

/-- The branch directions of the successful transfer. -/
def transferDirs : List Bool := [true, true]

def transferPath : List (Expr × Bool) × Tree := pathOf transferRel transferDirs

/-- The transfer path's spec without the record section (`PathSpec.fins`): the WETH9 fixture's
storage writes are its write outputs, which `Weth9Tx` opens in the storage trie, so its circuit
and its 52 public words are those `Weth9Tx`, `Weth9BlockCircuit` and the cargo tests read. -/
def transferSpec : PathSpec := { specAt transferRel transferDirs with fins := [] }

set_option maxRecDepth 100000 in
/-- Every fact the statements below use about the transfer path, in one kernel evaluation of the
lifted tree's walk and the path's spec (the kernel shares nothing between declarations). -/
theorem transfer_facts : (transferRel.walk transferDirs).isSome = true ∧ transferSpec.defs = [] ∧
    (transferSpec.plan.cds = [] ∧ transferSpec.plan.mems = []) ∧
    transferSpec.plan.base = [.env .callvalue, .env .caller, .arg (.lit 0) 36, .arg (.lit 0) 4] ∧
    transferSpec.plan.loads.length = 2 ∧ transferSpec.conds = transferPath.1 ∧
    transferSpec.outs = (transferPath.2.writes.flatMap fun (k, v) => [k, v]) ++ [.lit 1] ∧
    transferPath.2.writes.length = 2 ∧
    transferPath.2.leaf = some (.ret, .cons (.lit 1) .nil, 32) := by
  decide +kernel

theorem transferPath_some : (transferRel.walk transferDirs).isSome = true := transfer_facts.1

theorem transfer_walk : transferRel.walk transferDirs = some transferPath := walk_pathOf transferPath_some

theorem transferSpec_defs : transferSpec.defs = [] := transfer_facts.2.1

def transferCircuit : SlabCircuit := SlabM.build (lowerPath transferSpec)

theorem transferSpec_base : transferSpec.plan.base = [.env .callvalue, .env .caller, .arg (.lit 0) 36, .arg (.lit 0) 4] :=
  transfer_facts.2.2.2.1

theorem transferSpec_cds : transferSpec.plan.cds = [] := transfer_facts.2.2.1.1

theorem transferSpec_mems : transferSpec.plan.mems = [] := transfer_facts.2.2.1.2

theorem transferSpec_reqs : transferSpec.plan.reqs = [] := by decide +kernel

theorem transferSpec_shape : transferSpec.plan.loads.length = 2 ∧ transferSpec.conds = transferPath.1 ∧
    transferSpec.outs = (transferPath.2.writes.flatMap fun (k, v) => [k, v]) ++ [.lit 1] ∧
    transferPath.2.writes.length = 2 ∧
    transferPath.2.leaf = some (.ret, .cons (.lit 1) .nil, 32) :=
  transfer_facts.2.2.2.2

set_option maxRecDepth 100000 in
/-- `transfer_proved` from the transfer path's conclusion on words `pub` with values `vs`, for the
transfer path inside a larger circuit (`Weth9Tx`). `hP` is `lowerPath_body_sound` of
`transferSpec`; the other hypotheses are `transfer_proved`'s, about `vs`. -/
theorem transfer_of {w : Nat → BitVec 64} (pub : List WWord) (hlen : pub.length = transferSpec.size)
    (hP : ∀ env, PathHyp w env transferSpec pub → PathConcl w env transferSpec pub)
    (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes) (hargs : args.length = 64)
    (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hvalue : pubNat (pub.map (·.val w)) 0 = ctx.value.toNat)
    (hcaller : pubNat (pub.map (·.val w)) 1 = ctx.caller.toU256.toNat)
    (hwad : pubNat (pub.map (·.val w)) 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat)
    (hto : pubNat (pub.map (·.val w)) 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat)
    (hreadA : (storeOf ctx s (Nat.toU256 (pubNat (pub.map (·.val w)) 4))).toNat = pubNat (pub.map (·.val w)) 6)
    (hreadB : (storeOf ctx s (Nat.toU256 (pubNat (pub.map (·.val w)) 5))).toNat = pubNat (pub.map (·.val w)) 7) :
    (∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
        storeOf ctx e' = applyPairs
          [(Nat.toU256 (pubNat (pub.map (·.val w)) 8), Nat.toU256 (pubNat (pub.map (·.val w)) 9)),
           (Nat.toU256 (pubNat (pub.map (·.val w)) 10), Nat.toU256 (pubNat (pub.map (·.val w)) 11))]
          (storeOf ctx s) := by
  have hw := transfer_walk
  have hsh := transferSpec_shape
  generalize transferPath = p at hw hsh
  obtain ⟨cs, t'⟩ := p
  obtain ⟨hnl, hcs, houts, hwl, hleaf⟩ := hsh
  rw [transfer_rel ctx hcode args hargs hcd s hs hm]
  have := path_statement_of hw transferSpec (CondsCover.of_eq hcs) [.lit 1] houts hleaf pub hlen hP
    { ctx, store := storeOf ctx s } (DefsHold.of_nil transferSpec_defs) ?_ ?_
    (CdsHold.of_nil transferSpec_cds _ _) (MemsHold.of_nil transferSpec_mems _ _)
    (ReqsHold.of_nil transferSpec_reqs _ _) (strip s) rfl
  · rcases this with h | ⟨e', h, hst⟩
    · exact Or.inl h
    · right
      refine ⟨e', h, ?_⟩
      · rw [hst, hwl]
        have hnb : transferSpec.nb = 4 := by unfold PathSpec.nb; rw [transferSpec_base]; rfl
        have hnl' : transferSpec.nl = 2 := hnl
        rw [hnb, hnl']
        rfl
  · intro j e he
    rw [transferSpec_base] at he
    match j, he with
    | 0, he => cases he; exact hvalue
    | 1, he => cases he; exact hcaller
    | 2, he => cases he; simpa only [eval_arg_zero] using hwad
    | 3, he => cases he; simpa only [eval_arg_zero] using hto
  · intro j hj
    have hnb : transferSpec.nb = 4 := by unfold PathSpec.nb; rw [transferSpec_base]; rfl
    have hnl' : transferSpec.nl = 2 := hnl
    rw [hnb, hnl']
    rw [hnl'] at hj
    match j, hj with
    | 0, _ => exact hreadA
    | 1, _ => exact hreadB

set_option maxRecDepth 100000 in
/-- **A proof of WETH9's transfer circuit pins the deployed contract's run.** If a witness
satisfies `transferCircuit` with public words `pubIo`, then for every call context running the
deployed WETH9 bytes on `transfer` call data and every frame state at its first instruction
whose call value, caller and call data words are the published words 0-3 and whose token
storage holds published words 6 and 7 at published keys 4 and 5, Jaune's run of the frame
either halts exceptionally (gas, static call) or returns the word `1` and leaves the token's
storage equal to its entry storage with published word 9 written at key 8 and then word 11 at
key 10.

`hsat` is the proof's verification. `hcode`, `hargs`, `hcd`, `hs` and `hm` say the frame is a
call of the deployed code with this selector, at its first instruction. `hvalue`, `hcaller`,
`hwad` and `hto` are the verifier's comparison of the published words with the transaction;
`hreadA` and `hreadB` are its storage openings at the published keys under the pre-state
storage root. -/
theorem transfer_proved {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : transferCircuit.Sat pubIo w)
    (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes) (hargs : args.length = 64)
    (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hvalue : pubNat pubIo 0 = ctx.value.toNat)
    (hcaller : pubNat pubIo 1 = ctx.caller.toU256.toNat)
    (hwad : pubNat pubIo 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat)
    (hto : pubNat pubIo 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat)
    (hreadA : (storeOf ctx s (Nat.toU256 (pubNat pubIo 4))).toNat = pubNat pubIo 6)
    (hreadB : (storeOf ctx s (Nat.toU256 (pubNat pubIo 5))).toNat = pubNat pubIo 7) :
    (∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
        storeOf ctx e' = applyPairs
          [(Nat.toU256 (pubNat pubIo 8), Nat.toU256 (pubNat pubIo 9)),
           (Nat.toU256 (pubNat pubIo 10), Nat.toU256 (pubNat pubIo 11))] (storeOf ctx s) := by
  unfold transferCircuit at hsat
  obtain ⟨hpub, hP⟩ := SlabM.run_sound (lowerPath_sound w transferSpec) hsat
  generalize ((lowerPath transferSpec).run SlabSt.empty).1 = pub at hpub hP
  have hvals : pubIo = pub.words.map (·.val w) := hpub
  subst hvals
  exact transfer_of pub.words pub.len_eq hP ctx hcode args hargs hcd s hs hm hvalue hcaller hwad hto
    hreadA hreadB

#assert_std_axioms transfer_of transfer_proved

/-! ## Reverting paths -/

/-- **An accepted circuit of a reverting path pins the frame's run to a revert.** For a path of
`t` along `ds` that writes nothing and reverts with no data, and a frame whose run is `t`'s run
(`hrel`), a witness satisfying the path's circuit gives: the run halts exceptionally or reverts
with no data, in a state holding the entry storage.

`hw`, `hwr`, `hleaf`, `hdefs` and `hP` are facts about the lifted tree that an instance proves by
kernel evaluation; `hrel` is the lifting theorem of the entry point (`transfer_rel`, ...);
`hsat` is the proof's verification; `hatoms`, `hreads`, `hcds`, `hmems` and `hreqs` are the verifier's comparison of
the published words with the transaction (its call data) and its storage openings under the
pre-state root. -/
theorem revert_run {t : Tree} {ds : List Bool} {P : PathSpec} (hw : (t.walk ds).isSome = true)
    (hwr : (pathOf t ds).2.writes = []) (hleaf : (pathOf t ds).2.leaf = some (.revert, .nil, 0))
    (hP : specAt t ds = P) (hdefs : P.defs = [])
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (SlabM.build (lowerPath P)).Sat pubIo w)
    (ctx : CallContext) (s : Frame.State)
    (hrel : Res.of (Frame.run ⟨0, ctx, s⟩) = t.run { ctx, store := storeOf ctx s } (strip s))
    (hatoms : ∀ j e, P.plan.base[j]? = some e →
      pubNat pubIo j = (e.eval { ctx, store := storeOf ctx s }).toNat)
    (hreads : ∀ j, j < P.nl →
      (storeOf ctx s (Nat.toU256 (pubNat pubIo (P.nb + j)))).toNat = pubNat pubIo (P.nb + P.nl + j))
    (hcds : CdsHold P pubIo { ctx, store := storeOf ctx s })
    (hmems : MemsHold P pubIo { ctx, store := storeOf ctx s })
    (hreqs : ReqsHold P pubIo { ctx, store := storeOf ctx s }) :
    (∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .reverted [] e' ∧ storeOf ctx e' = storeOf ctx s := by
  subst hP
  have houts : (specAt t ds).outs = ((pathOf t ds).2.writes.flatMap fun (k, v) => [k, v]) ++ [] := by
    show outsOf _ = _
    unfold outsOf
    obtain ⟨he, hwa⟩ := Tree.ends_of_leaf hleaf
    rw [he, hwa]
    rfl
  rw [hrel]
  rcases path_statement (cs := (pathOf t ds).1) (t' := (pathOf t ds).2) (walk_pathOf hw)
    (specAt t ds) (specOf_cover _ _) [] houts hleaf hsat { ctx, store := storeOf ctx s }
    (DefsHold.of_nil hdefs) hatoms hreads hcds hmems hreqs (strip s) rfl
    with h | ⟨e', h, hst⟩
  · exact Or.inl h
  · rw [hwr] at hst
    exact Or.inr ⟨e', h, hst⟩

#assert_std_axioms revert_run

/-- The path on which a call sends value: `iszero(callvalue)` is zero, then a revert. -/
def valueRevertSpec : PathSpec :=
  { plan := { base := [.env .callvalue] }, defs := [],
    conds := [(.op1 .iszero (.env .callvalue), false)], outs := [] }

def valueRevertCircuit : SlabCircuit := SlabM.build (lowerPath valueRevertSpec)

set_option maxRecDepth 100000 in
theorem valueRevertSpec_transfer : (transferRel.walk [false]).isSome = true ∧
    (pathOf transferRel [false]).2.writes = [] ∧
    (pathOf transferRel [false]).2.leaf = some (.revert, .nil, 0) ∧
    specAt transferRel [false] = valueRevertSpec := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem valueRevertSpec_approve : (approveRel.walk [false]).isSome = true ∧
    (pathOf approveRel [false]).2.writes = [] ∧
    (pathOf approveRel [false]).2.leaf = some (.revert, .nil, 0) ∧
    specAt approveRel [false] = valueRevertSpec := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem valueRevertSpec_transferFrom : (transferFromRel.walk [false]).isSome = true ∧
    (pathOf transferFromRel [false]).2.writes = [] ∧
    (pathOf transferFromRel [false]).2.leaf = some (.revert, .nil, 0) ∧
    specAt transferFromRel [false] = valueRevertSpec := by
  decide +kernel

theorem valueRevert_atoms {pubIo : List (BitVec 64)} (env : Env)
    (hvalue : pubNat pubIo 0 = env.ctx.value.toNat) :
    ∀ j e, valueRevertSpec.plan.base[j]? = some e → pubNat pubIo j = (e.eval env).toNat
  | 0, _, he => by cases he; exact hvalue

theorem valueRevert_reads {pubIo : List (BitVec 64)} (st : U256 → U256) :
    ∀ j, j < valueRevertSpec.nl →
      (st (Nat.toU256 (pubNat pubIo (valueRevertSpec.nb + j)))).toNat =
        pubNat pubIo (valueRevertSpec.nb + valueRevertSpec.nl + j) :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

/-- **A proof of the value circuit pins WETH9's `transfer` to a revert.** If a witness satisfies
`valueRevertCircuit` with public words `pubIo`, then for every call context running the
deployed WETH9 bytes on `transfer` call data and every frame state at its first instruction
whose call value is published word 0, Jaune's run of the frame halts exceptionally or reverts
with no data, in a state whose token storage is its entry storage. `hsat` is the proof's
verification; `hcode`, `hargs`, `hcd`, `hs`, `hm` say the frame is this call at its first
instruction; `hvalue` is the verifier's comparison with the transaction's value. -/
theorem transferValueRevert_proved {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : valueRevertCircuit.Sat pubIo w)
    (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes) (hargs : args.length = 64)
    (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hvalue : pubNat pubIo 0 = ctx.value.toNat) :
    (∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .reverted [] e' ∧ storeOf ctx e' = storeOf ctx s :=
  have h := valueRevertSpec_transfer
  revert_run h.1 h.2.1 h.2.2.1 h.2.2.2 rfl hsat ctx s
    (transfer_rel ctx hcode args hargs hcd s hs hm) (valueRevert_atoms _ hvalue) (valueRevert_reads _)
    (CdsHold.of_nil rfl _ _) (MemsHold.of_nil rfl _ _) (ReqsHold.of_nil rfl _ _)

#assert_std_axioms transferValueRevert_proved

/-- **A proof of the value circuit pins WETH9's `approve` to a revert**, as
`transferValueRevert_proved` does for `transfer`. -/
theorem approveValueRevert_proved {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : valueRevertCircuit.Sat pubIo w)
    (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes) (hargs : args.length = 64)
    (hcd : ctx.calldata = [0x09, 0x5e, 0xa7, 0xb3] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hvalue : pubNat pubIo 0 = ctx.value.toNat) :
    (∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .reverted [] e' ∧ storeOf ctx e' = storeOf ctx s :=
  have h := valueRevertSpec_approve
  revert_run h.1 h.2.1 h.2.2.1 h.2.2.2 rfl hsat ctx s
    (approve_rel ctx hcode args hargs hcd s hs hm) (valueRevert_atoms _ hvalue) (valueRevert_reads _)
    (CdsHold.of_nil rfl _ _) (MemsHold.of_nil rfl _ _) (ReqsHold.of_nil rfl _ _)

#assert_std_axioms approveValueRevert_proved

/-- **A proof of the value circuit pins WETH9's `transferFrom` to a revert**, as
`transferValueRevert_proved` does for `transfer`, on 96 argument bytes. -/
theorem transferFromValueRevert_proved {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : valueRevertCircuit.Sat pubIo w)
    (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes) (hargs : args.length = 96)
    (hcd : ctx.calldata = [0x23, 0xb8, 0x72, 0xdd] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hvalue : pubNat pubIo 0 = ctx.value.toNat) :
    (∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .reverted [] e' ∧ storeOf ctx e' = storeOf ctx s :=
  have h := valueRevertSpec_transferFrom
  revert_run h.1 h.2.1 h.2.2.1 h.2.2.2 rfl hsat ctx s
    (transferFrom_rel ctx hcode args hargs hcd s hs hm) (valueRevert_atoms _ hvalue)
    (valueRevert_reads _)
    (CdsHold.of_nil rfl _ _) (MemsHold.of_nil rfl _ _) (ReqsHold.of_nil rfl _ _)

#assert_std_axioms transferFromValueRevert_proved

/-! ### `transfer` with too small a balance -/

/-- No value sent, then the sender's balance is below the amount. -/
def transferBalanceDirs : List Bool := [true, false]

def transferBalanceRevertSpec : PathSpec := specAt transferRel transferBalanceDirs

def transferBalanceRevertCircuit : SlabCircuit := SlabM.build (lowerPath transferBalanceRevertSpec)

set_option maxRecDepth 100000 in
theorem transferBalanceRevert_shape : (transferRel.walk transferBalanceDirs).isSome = true ∧
    (pathOf transferRel transferBalanceDirs).2.writes = [] ∧
    (pathOf transferRel transferBalanceDirs).2.leaf = some (.revert, .nil, 0) ∧
    transferBalanceRevertSpec.defs = [] ∧
    transferBalanceRevertSpec.plan.base = [.env .callvalue, .env .caller, .arg (.lit 0) 36] ∧
    transferBalanceRevertSpec.nb = 3 ∧ transferBalanceRevertSpec.nl = 1 ∧ (transferBalanceRevertSpec.plan.cds = [] ∧ transferBalanceRevertSpec.plan.mems = []) := by
  decide +kernel

/-- **A proof of the balance circuit pins WETH9's `transfer` to a revert.** If a witness
satisfies `transferBalanceRevertCircuit` with public words `pubIo`, then for every call context
running the deployed WETH9 bytes on `transfer` call data and every frame state at its first
instruction whose call value, caller and amount (call data word at 36) are published words
0-2 and whose token storage holds published word 4 at published key 3, Jaune's run of the
frame halts exceptionally or reverts with no data, in a state whose token storage is its entry
storage. The circuit checks that key 3 is `keccak(caller ‖ 3)`, the caller's balance slot.
`hsat` is the proof's verification; `hcode`, `hargs`, `hcd`, `hs`, `hm` say the frame is this
call at its first instruction; `hvalue`, `hcaller`, `hwad` are the verifier's comparison with
the transaction; `hread` is its storage opening at key 3 under the pre-state storage root. -/
theorem transferBalanceRevert_proved {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : transferBalanceRevertCircuit.Sat pubIo w)
    (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes) (hargs : args.length = 64)
    (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hvalue : pubNat pubIo 0 = ctx.value.toNat)
    (hcaller : pubNat pubIo 1 = ctx.caller.toU256.toNat)
    (hwad : pubNat pubIo 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat)
    (hread : (storeOf ctx s (Nat.toU256 (pubNat pubIo 3))).toNat = pubNat pubIo 4) :
    (∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .reverted [] e' ∧ storeOf ctx e' = storeOf ctx s := by
  obtain ⟨hw, hwr, hleaf, hdefs, hbase, hnb, hnl, hcd0, hmm0⟩ := transferBalanceRevert_shape
  refine revert_run (P := transferBalanceRevertSpec) hw hwr hleaf rfl hdefs hsat ctx s
    (transfer_rel ctx hcode args hargs hcd s hs hm) ?_ ?_ (CdsHold.of_nil hcd0 _ _)
    (MemsHold.of_nil hmm0 _ _) (ReqsHold.of_nil (by decide +kernel) _ _)
  · intro j e he
    rw [hbase] at he
    match j, he with
    | 0, he => cases he; exact hvalue
    | 1, he => cases he; exact hcaller
    | 2, he => cases he; simpa only [eval_arg_zero] using hwad
  · intro j hj
    rw [hnb, hnl]
    rw [hnl] at hj
    match j, hj with
    | 0, _ => exact hread

#assert_std_axioms transferBalanceRevert_proved

/-! ### `transferFrom` with too small a balance or allowance -/

/-- No value sent, then the source's balance is below the amount. -/
def transferFromBalanceDirs : List Bool := [true, false]

def transferFromBalanceRevertSpec : PathSpec := specAt transferFromRel transferFromBalanceDirs

def transferFromBalanceRevertCircuit : SlabCircuit :=
  SlabM.build (lowerPath transferFromBalanceRevertSpec)

set_option maxRecDepth 100000 in
theorem transferFromBalanceRevert_shape :
    (transferFromRel.walk transferFromBalanceDirs).isSome = true ∧
    (pathOf transferFromRel transferFromBalanceDirs).2.writes = [] ∧
    (pathOf transferFromRel transferFromBalanceDirs).2.leaf = some (.revert, .nil, 0) ∧
    transferFromBalanceRevertSpec.defs = [] ∧
    transferFromBalanceRevertSpec.plan.base = [.env .callvalue, .arg (.lit 0) 4, .arg (.lit 0) 68] ∧
    transferFromBalanceRevertSpec.nb = 3 ∧ transferFromBalanceRevertSpec.nl = 1 ∧ (transferFromBalanceRevertSpec.plan.cds = [] ∧ transferFromBalanceRevertSpec.plan.mems = []) := by
  decide +kernel

/-- **A proof of the balance circuit pins WETH9's `transferFrom` to a revert.** If a witness
satisfies `transferFromBalanceRevertCircuit` with public words `pubIo`, then for every call
context running the deployed WETH9 bytes on `transferFrom` call data and every frame state at
its first instruction whose call value, source (call data word at 4) and amount (word at 68)
are published words 0-2 and whose token storage holds published word 4 at published key 3,
Jaune's run of the frame halts exceptionally or reverts with no data, in a state whose token
storage is its entry storage. The circuit checks that key 3 is the source's balance slot
`keccak(source ‖ 3)`. Hypotheses are discharged as in `transferBalanceRevert_proved`. -/
theorem transferFromBalanceRevert_proved {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : transferFromBalanceRevertCircuit.Sat pubIo w)
    (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes) (hargs : args.length = 96)
    (hcd : ctx.calldata = [0x23, 0xb8, 0x72, 0xdd] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hvalue : pubNat pubIo 0 = ctx.value.toNat)
    (hsrc : pubNat pubIo 1 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat)
    (hwad : pubNat pubIo 2 = (Bytes.toU256 (ctx.calldata.sliceD 68 32 0)).toNat)
    (hread : (storeOf ctx s (Nat.toU256 (pubNat pubIo 3))).toNat = pubNat pubIo 4) :
    (∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .reverted [] e' ∧ storeOf ctx e' = storeOf ctx s := by
  obtain ⟨hw, hwr, hleaf, hdefs, hbase, hnb, hnl, hcd0, hmm0⟩ := transferFromBalanceRevert_shape
  refine revert_run (P := transferFromBalanceRevertSpec) hw hwr hleaf rfl hdefs hsat ctx s
    (transferFrom_rel ctx hcode args hargs hcd s hs hm) ?_ ?_ (CdsHold.of_nil hcd0 _ _)
    (MemsHold.of_nil hmm0 _ _) (ReqsHold.of_nil (by decide +kernel) _ _)
  · intro j e he
    rw [hbase] at he
    match j, he with
    | 0, he => cases he; exact hvalue
    | 1, he => cases he; simpa only [eval_arg_zero] using hsrc
    | 2, he => cases he; simpa only [eval_arg_zero] using hwad
  · intro j hj
    rw [hnb, hnl]
    rw [hnl] at hj
    match j, hj with
    | 0, _ => exact hread

#assert_std_axioms transferFromBalanceRevert_proved

/-- No value sent, the balance suffices, the source is not the caller, the caller's allowance is
not the maximum word, and it is below the amount. -/
def transferFromAllowanceDirs : List Bool := [true, true, false, false, false]

def transferFromAllowanceRevertSpec : PathSpec := specAt transferFromRel transferFromAllowanceDirs

def transferFromAllowanceRevertCircuit : SlabCircuit :=
  SlabM.build (lowerPath transferFromAllowanceRevertSpec)

set_option maxRecDepth 100000 in
theorem transferFromAllowanceRevert_shape :
    (transferFromRel.walk transferFromAllowanceDirs).isSome = true ∧
    (pathOf transferFromRel transferFromAllowanceDirs).2.writes = [] ∧
    (pathOf transferFromRel transferFromAllowanceDirs).2.leaf = some (.revert, .nil, 0) ∧
    transferFromAllowanceRevertSpec.defs = [] ∧
    transferFromAllowanceRevertSpec.plan.base = [.env .callvalue, .arg (.lit 0) 4, .arg (.lit 0) 68, .env .caller] ∧
    transferFromAllowanceRevertSpec.nb = 4 ∧ transferFromAllowanceRevertSpec.nl = 2 ∧ (transferFromAllowanceRevertSpec.plan.cds = [] ∧ transferFromAllowanceRevertSpec.plan.mems = []) := by
  decide +kernel

/-- **A proof of the allowance circuit pins WETH9's `transferFrom` to a revert.** If a witness
satisfies `transferFromAllowanceRevertCircuit` with public words `pubIo`, then for every call
context running the deployed WETH9 bytes on `transferFrom` call data and every frame state at
its first instruction whose call value, source (call data word at 4), amount (word at 68) and
caller are published words 0-3 and whose token storage holds published words 6 and 7 at
published keys 4 and 5, Jaune's run of the frame halts exceptionally or reverts with no data,
in a state whose token storage is its entry storage. The circuit checks that key 4 is the
source's balance slot `keccak(source ‖ 3)` and key 5 the caller's allowance slot
`keccak(caller ‖ keccak(source ‖ 4))`. Hypotheses are discharged as in
`transferBalanceRevert_proved`, with `hreadA` and `hreadB` the two storage openings. -/
theorem transferFromAllowanceRevert_proved {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : transferFromAllowanceRevertCircuit.Sat pubIo w)
    (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes) (hargs : args.length = 96)
    (hcd : ctx.calldata = [0x23, 0xb8, 0x72, 0xdd] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hvalue : pubNat pubIo 0 = ctx.value.toNat)
    (hsrc : pubNat pubIo 1 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat)
    (hwad : pubNat pubIo 2 = (Bytes.toU256 (ctx.calldata.sliceD 68 32 0)).toNat)
    (hcaller : pubNat pubIo 3 = ctx.caller.toU256.toNat)
    (hreadA : (storeOf ctx s (Nat.toU256 (pubNat pubIo 4))).toNat = pubNat pubIo 6)
    (hreadB : (storeOf ctx s (Nat.toU256 (pubNat pubIo 5))).toNat = pubNat pubIo 7) :
    (∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .reverted [] e' ∧ storeOf ctx e' = storeOf ctx s := by
  obtain ⟨hw, hwr, hleaf, hdefs, hbase, hnb, hnl, hcd0, hmm0⟩ := transferFromAllowanceRevert_shape
  refine revert_run (P := transferFromAllowanceRevertSpec) hw hwr hleaf rfl hdefs hsat ctx s
    (transferFrom_rel ctx hcode args hargs hcd s hs hm) ?_ ?_ (CdsHold.of_nil hcd0 _ _)
    (MemsHold.of_nil hmm0 _ _) (ReqsHold.of_nil (by decide +kernel) _ _)
  · intro j e he
    rw [hbase] at he
    match j, he with
    | 0, he => cases he; exact hvalue
    | 1, he => cases he; simpa only [eval_arg_zero] using hsrc
    | 2, he => cases he; simpa only [eval_arg_zero] using hwad
    | 3, he => cases he; exact hcaller
  · intro j hj
    rw [hnb, hnl]
    rw [hnl] at hj
    match j, hj with
    | 0, _ => exact hreadA
    | 1, _ => exact hreadB

#assert_std_axioms transferFromAllowanceRevert_proved

/-! ## The transfer circuit with its Keccak permutations as calls -/

/-- `transferCircuit` with each of its two Keccak-f slots a call of `Dsig.Compiler.SlabCall.keccakFCo`
(`KeccakCall.liftKeccak`). This is the circuit the prover runs. -/
def transferCalls : Option Dsig.Compiler.SlabCall.Circuit := PanZk.Keccak.KeccakCall.liftKeccak transferCircuit

set_option maxRecDepth 100000 in
/-- `transfer_proved` for `transferCalls`, with the same hypotheses. Who discharges `hc`: the
emitter, which writes the circuit only when `transferCalls` returns it. -/
theorem transfer_proved_calls {c : Dsig.Compiler.SlabCall.Circuit} (hc : transferCalls = some c)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : c.Sat pubIo w)
    (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes) (hargs : args.length = 64)
    (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hvalue : pubNat pubIo 0 = ctx.value.toNat)
    (hcaller : pubNat pubIo 1 = ctx.caller.toU256.toNat)
    (hwad : pubNat pubIo 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat)
    (hto : pubNat pubIo 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat)
    (hreadA : (storeOf ctx s (Nat.toU256 (pubNat pubIo 4))).toNat = pubNat pubIo 6)
    (hreadB : (storeOf ctx s (Nat.toU256 (pubNat pubIo 5))).toNat = pubNat pubIo 7) :
    (∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
        storeOf ctx e' = applyPairs
          [(Nat.toU256 (pubNat pubIo 8), Nat.toU256 (pubNat pubIo 9)),
           (Nat.toU256 (pubNat pubIo 10), Nat.toU256 (pubNat pubIo 11))] (storeOf ctx s) :=
  PanZk.Keccak.KeccakCall.liftKeccak_carries _ c hc pubIo _
    (fun _ h => transfer_proved h ctx hcode args hargs hcd s hs hm hvalue hcaller hwad hto hreadA hreadB)
    w hsat

#assert_std_axioms transfer_proved_calls

end Dreggference.Evm.Weth9
