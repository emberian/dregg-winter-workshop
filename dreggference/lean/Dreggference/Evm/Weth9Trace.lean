-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Weth9Lift
import Dreggference.Evm.SymTrace
import Dsig.Tactics.StdAxioms

/-!
# WETH9's other entry points: every execution where the lifter can, one execution elsewhere

`decimals()` packs its word with `EXP`: `exec` lifts it whole, and `decimals_run` states for every
call of `decimals()` on the deployed bytes, at any fork and with any world, caller, value and gas,
that `Jaune.Frame.run` is the lifted tree. `totalSupply()` reads `BALANCE`, an observation of the
world: `totalSupply_run` states the same with the balance as the environment's observation, as
an agreement (`Res.Agrees`): the tree describes every run in which the observation is the word
`BALANCE` returns.

`trace` lifts one execution of a call written down here (`callOf`, `frameAt`), with no fact
assumed about the call (`Cfg` empty: the dispatch on the selector, the value check and the
string length are guarded). For `decimals()`, `name()`, `symbol()` and `totalSupply()` the traced
tree's guards hold in that call's environment (`trace_described`), so the trees without
observations are never `off` there; the `#guard`s check that each traced tree's run on the frame
written down is Jaune's own run of the call, output for output.

`withdraw(uint256)` lifts through its `CALL` (program counter 2724) as a `call` node
in both modes. `name()` stops in `exec` at an `MSTORE` whose offset depends on the stored
string's length (program counter 217); `trace` lifts it.
-/

namespace Dreggference.Evm.Weth9
open Jaune Dreggference.Evm.Sym
set_option autoImplicit false

/-! ## `decimals()`: every execution -/

def decimalsCfg : Cfg := { selector := some 0x313ce567, cdsize := some 4 }
def decimalsTree : Tree := (exec decimalsCfg table.getOp table.jumpOk 300 .entry).toOption.getD .invalid

set_option maxRecDepth 100000 in
theorem decimals_lifted : Lifted (exec decimalsCfg table.getOp table.jumpOk 300 .entry) = true := by
  decide +kernel

theorem decimals_lift :
    exec decimalsCfg table.getOp table.jumpOk 300 .entry = .ok decimalsTree ∧
      decimalsTree.closed = true := by
  obtain ⟨t, ht, hcl⟩ := Lifted.ok decimals_lifted
  unfold decimalsTree
  rw [ht]
  exact ⟨rfl, hcl⟩

/-- The configuration of an entry point called with its four selector bytes alone holds. -/
theorem holds_selector (sel : Bytes) (hsel : sel.length = 4) (ctx : CallContext)
    (hcd : ctx.calldata = sel) :
    ({ selector := some (Bytes.toNat sel), cdsize := some 4 } : Cfg).Holds ctx where
  features := fun _ h => by cases h
  selector := fun v hv => by
    cases hv
    rw [hcd]
    match sel, hsel with
    | [a, b, c, d], _ =>
      exact selector_word [a, b, c, d] (List.replicate 28 0) rfl (by simp)
  cdsize := fun v hv => by
    cases hv
    rw [hcd, hsel]

/-- **`decimals()`.** For every call context running the deployed bytes on call data `313ce567`,
at any fork, with any world, caller, value and gas, and every frame state at its first
instruction, the frame's run is the lifted tree. -/
theorem decimals_run (ctx : CallContext) (hcode : ctx.code = code)
    (hcd : ctx.calldata = [0x31, 0x3c, 0xe5, 0x67])
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = decimalsTree.run { ctx, store := storeOf ctx s } (strip s) :=
  run_entry decimals_lift.1 decimals_lift.2 ctx (hcode ▸ reads)
    (holds_selector [0x31, 0x3c, 0xe5, 0x67] rfl ctx hcd) s hs hm

/-! ## `totalSupply()`: every execution, with `BALANCE` observed -/

def totalSupplyCfg : Cfg := { selector := some 0x18160ddd, cdsize := some 4 }
def totalSupplyTree : Tree :=
  (exec totalSupplyCfg table.getOp table.jumpOk 300 .entry).toOption.getD .invalid

set_option maxRecDepth 100000 in
theorem totalSupply_lifted :
    (exec totalSupplyCfg table.getOp table.jumpOk 300 .entry).toOption.isSome = true ∧
      totalSupplyTree.census.effs = 1 := by
  decide +kernel

theorem totalSupply_lift :
    exec totalSupplyCfg table.getOp table.jumpOk 300 .entry = .ok totalSupplyTree := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp totalSupply_lifted.1
  unfold totalSupplyTree
  cases h : exec totalSupplyCfg table.getOp table.jumpOk 300 .entry with
  | error _ => rw [h] at ht; cases ht
  | ok t' => rfl

/-- **`totalSupply()`.** For every call context running the deployed bytes on call data
`18160ddd`, at any fork, with any world, caller, value and gas, every frame state at its first
instruction and any observations, the frame's run is the lifted tree's wherever the tree
describes it: wherever the observation is the word `BALANCE` returns. -/
theorem totalSupply_run (ctx : CallContext) (hcode : ctx.code = code)
    (hcd : ctx.calldata = [0x18, 0x16, 0x0d, 0xdd])
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (obs : Nat → U256) :
    (Res.of (Frame.run ⟨0, ctx, s⟩)).Agrees
      (totalSupplyTree.run { ctx, store := storeOf ctx s, obs } (strip s)) :=
  exec_cont (env := { ctx, store := storeOf ctx s, obs })
    (holds_selector [0x18, 0x16, 0x0d, 0xdd] rfl ctx hcd) (hcode ▸ reads) 300 .entry _
    totalSupply_lift s (match_entry _ s hs hm rfl)

#assert_std_axioms decimals_run totalSupply_run

/-! ## One execution of a call written down -/

def tokenAddr : Address := 0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2

/-- WETH9's slots 0, 1 and 2: `"Wrapped Ether"`, `"WETH"` (short strings, length doubled in the
last byte) and `18`. -/
def nameWord : Nat := 0x577261707065642045746865720000000000000000000000000000000000001a
def symbolWord : Nat := 0x5745544800000000000000000000000000000000000000000000000000000008

def storeAt : U256 → U256 := fun k =>
  if k = 0 then Nat.toU256 nameWord
  else if k = 1 then Nat.toU256 symbolWord
  else if k = 2 then Nat.toU256 18
  else 0

/-- The token's balance in the frame written down. -/
def balanceAt : U256 := Nat.toU256 2717000000000000000000000

def callOf (cd : Bytes) : CallContext :=
  { (default : CallContext) with recipient := tokenAddr, calldata := cd, code := code }

/-- What the expressions are in the call written down; the observation is the token's balance. -/
def envAt (cd : Bytes) : Env := { ctx := callOf cd, store := storeAt, obs := fun _ => balanceAt }

def evAt (cd : Bytes) : Expr → Nat := fun e => (e.eval (envAt cd)).toNat

theorem evAt_of (cd : Bytes) : EvOf (envAt cd) (evAt cd) := fun _ => rfl

def decimalsCd : Bytes := [0x31, 0x3c, 0xe5, 0x67]
def nameCd : Bytes := [0x06, 0xfd, 0xde, 0x03]
def symbolCd : Bytes := [0x95, 0xd8, 0x9b, 0x41]
def totalSupplyCd : Bytes := [0x18, 0x16, 0x0d, 0xdd]
def withdrawCd : Bytes := [0x2e, 0x1a, 0x7d, 0x4d] ++ (Nat.toU256 0).toBytes

/-- The tree `trace` lifts for a call written down, assuming nothing about the call. -/
def traced (cd : Bytes) (fuel : Nat) : Except Stuck Tree :=
  trace {} table.getOp table.jumpOk (evAt cd) fuel .entry

def tracedTree (cd : Bytes) (fuel : Nat) : Tree := (traced cd fuel).toOption.getD .invalid

/-- The lift succeeded with a tree without observations. -/
def tracedEffFree (cd : Bytes) (fuel : Nat) : Bool :=
  match traced cd fuel with
  | .ok t => t.effFree
  | .error _ => false

theorem traced_ok {cd : Bytes} {fuel : Nat} (h : tracedEffFree cd fuel = true) :
    traced cd fuel = .ok (tracedTree cd fuel) ∧ (tracedTree cd fuel).effFree = true := by
  unfold tracedEffFree at h
  unfold tracedTree
  cases ht : traced cd fuel with
  | error _ => rw [ht] at h; cases h
  | ok t => rw [ht] at h; exact ⟨rfl, h⟩

/-- A traced tree without observations is never `off` in the environment it was traced from. -/
theorem traced_ne_off {cd : Bytes} {fuel : Nat} (h : tracedEffFree cd fuel = true) (e : Frame.State) :
    (tracedTree cd fuel).run (envAt cd) e ≠ .off :=
  Tree.run_ne_off_of_described _ _ (trace_described (evAt_of cd) (traced_ok h).1) (traced_ok h).2 e

set_option maxRecDepth 100000 in
example : tracedEffFree decimalsCd 300 = true ∧ (tracedTree decimalsCd 300).census.guards = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
example : tracedEffFree nameCd 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
example : tracedEffFree symbolCd 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `decimals()`, `name()` and `symbol()` traced on the call written down: never `off` there. -/
example (e : Frame.State) : (tracedTree decimalsCd 300).run (envAt decimalsCd) e ≠ .off :=
  traced_ne_off (by decide +kernel) e

set_option maxRecDepth 100000 in
example (e : Frame.State) : (tracedTree nameCd 2000).run (envAt nameCd) e ≠ .off :=
  traced_ne_off (by decide +kernel) e

set_option maxRecDepth 100000 in
example (e : Frame.State) : (tracedTree symbolCd 2000).run (envAt symbolCd) e ≠ .off :=
  traced_ne_off (by decide +kernel) e

set_option maxRecDepth 100000 in
/-- `totalSupply()` traced: its guards hold where it was traced; its one observation is
`BALANCE`. -/
example : (traced totalSupplyCd 300).toOption.isSome = true ∧
    (tracedTree totalSupplyCd 300).census.effs = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
example : (tracedTree totalSupplyCd 300).Described (envAt totalSupplyCd) := by
  have h : traced totalSupplyCd 300 = .ok (tracedTree totalSupplyCd 300) := by
    unfold tracedTree
    cases ht : traced totalSupplyCd 300 with
    | error _ =>
      have : (traced totalSupplyCd 300).toOption.isSome = true := by decide +kernel
      rw [ht] at this; cases this
    | ok _ => rfl
  exact trace_described (evAt_of _) h

/-! ## Where the lifter stops -/

set_option maxRecDepth 100000 in
/-- `withdraw(uint256)` lifts through its `CALL` (program counter 2724), which sends the ether to
the caller, in both modes. -/
example : (exec { selector := some 0x2e1a7d4d, cdsize := some 36 }
    table.getOp table.jumpOk 600 .entry).toOption.isSome = true ∧
    (traced withdrawCd 600).toOption.isSome = true := by
  decide +kernel

/-- Stopped at the program counter `pc` at an `MSTORE` whose offset is not a literal. -/
def stuckAtMstore (pc : Nat) : Except Stuck Tree → Bool
  | .error ⟨p, some (.next (.plain .mstore)), .literal 0⟩ => p == pc
  | _ => false

set_option maxRecDepth 100000 in
/-- `name()` stops in `exec` at an `MSTORE` at an offset computed from the stored string. -/
example : stuckAtMstore 217 (exec { selector := some 0x06fdde03, cdsize := some 4 }
    table.getOp table.jumpOk 600 .entry) = true := by
  decide +kernel

/-! ## The traced trees run as Jaune runs the call -/

/-- The frame written down: the token's slots and balance, 100,000 gas, nothing warm. -/
def frameAt : Frame.State :=
  { machine := { stack := [], memory := .empty, gasLeft := 100000, returnData := [] },
    world :=
      { state := ((((∅ : Jaune.State).setStorageValue tokenAddr 0 (Nat.toU256 nameWord)).setStorageValue
          tokenAddr 1 (Nat.toU256 symbolWord)).setStorageValue tokenAddr 2 (Nat.toU256 18)).setBalance
          tokenAddr balanceAt
        transientStorage := ∅ },
    substate := { logs := [], refund := 0, selfDestructs := ∅, accessedAddresses := ∅,
                  accessedStorageKeys := ∅ },
    trail := { createdAccounts := ∅ } }

/-- The kind and output of a result. -/
def resOutput : Res → Option (Bool × Bytes)
  | .finished out _ => some (true, out)
  | .reverted out _ => some (false, out)
  | _ => none

/-- The traced tree's run on the frame written down ends as Jaune's run of the call. -/
def sameAsJaune (cd : Bytes) (fuel : Nat) : Bool :=
  let jaune := resOutput (Res.of (Frame.run ⟨0, callOf cd, frameAt⟩))
  jaune.isSome && resOutput ((tracedTree cd fuel).run (envAt cd) (strip frameAt)) == jaune

-- The frame's storage is the environment's at the slots read.
#guard [0, 1, 2, 3].all fun k => storeOf (callOf []) frameAt (Nat.toU256 k) == storeAt (Nat.toU256 k)
#guard sameAsJaune decimalsCd 300
#guard sameAsJaune nameCd 2000
#guard sameAsJaune symbolCd 2000
#guard sameAsJaune totalSupplyCd 300
#guard resOutput ((tracedTree decimalsCd 300).run (envAt decimalsCd) (strip frameAt)) ==
  some (true, (Nat.toU256 18).toBytes)
#guard resOutput ((tracedTree totalSupplyCd 300).run (envAt totalSupplyCd) (strip frameAt)) ==
  some (true, balanceAt.toBytes)

-- `withdraw(0)` traced through its `CALL`: read with the call's status word 1 and its empty
-- return data, the tree's run is Jaune's run of the call, whose child (the caller's empty code)
-- Jaune runs inside the `call` node; read with another status word, it is `off`.
def withdrawEnv : Env := { envAt withdrawCd with obs := fun _ => 1 }
#guard (tracedTree withdrawCd 600).census.calls == 1
#guard (resOutput (Res.of (Frame.run ⟨0, callOf withdrawCd, frameAt⟩))).isSome
#guard resOutput ((tracedTree withdrawCd 600).run withdrawEnv (strip frameAt)) ==
  resOutput (Res.of (Frame.run ⟨0, callOf withdrawCd, frameAt⟩))
#guard match (tracedTree withdrawCd 600).run { withdrawEnv with obs := fun _ => 0 } (strip frameAt) with
  | .off => true
  | _ => false

-- A call the traced tree does not describe: with value sent, `decimals()` reverts in Jaune and the
-- tree's guard on `CALLVALUE` fails, so its run is `off`; with another balance observed,
-- `totalSupply()`'s tree is `off`.
#guard resOutput (Res.of (Frame.run ⟨0, { callOf decimalsCd with value := 1 }, frameAt⟩)) ==
  some (false, [])
#guard match (tracedTree decimalsCd 300).run
    { envAt decimalsCd with ctx := { callOf decimalsCd with value := 1 } } (strip frameAt) with
  | .off => true
  | _ => false
#guard match (tracedTree totalSupplyCd 300).run
    { envAt totalSupplyCd with obs := fun _ => 0 } (strip frameAt) with
  | .off => true
  | _ => false

end Dreggference.Evm.Weth9
