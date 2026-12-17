-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymSound
import Dreggference.Evm.Weth9Code

/-!
# WETH9's `transfer` and `balanceOf`, lifted from the deployed bytes

`transfer_run`, `transferFrom_run`, `approve_run`, `balanceOf_run` and `allowance_run` state,
for every call context running the deployed WETH9 runtime (`Weth9Code`) on call data
`selector ‖ args` with the entry point's argument length, at any fork and with any world, gas,
value and caller, that `Jaune.Frame.run` from the first instruction is the lifted tree read
against the token's storage at entry. The trees are computed by `exec` and checked by the
kernel; nothing in them was written by hand.

`decimals()` and `totalSupply()` lift too (`Weth9Trace`): `EXP` at a literal exponent and
`BALANCE` as an observation. `withdraw` stops at its `CALL`, outside the lifted instructions,
and `name` and `symbol` stop in `exec` at an `MSTORE` whose offset depends on the stored string's
length (program counters 217 and 770); `trace` lifts them along one execution. `deposit` (four
bytes of call data) lifts whole; `Weth9Trace.holds_selector` is the selector fact for four-byte
call data.
-/

namespace Dreggference.Evm.Weth9
open Jaune Dreggference.Evm.Sym
set_option autoImplicit false

def table : Code := Code.ofBytes 12 bytes

set_option maxRecDepth 100000 in
theorem bytes_length : bytes.length = 3124 := by rfl

theorem reads : Reads code table.getOp table.jumpOk :=
  ⟨Code.getOp_eq 12 bytes (by rw [bytes_length]; decide),
   Code.jumpable 12 bytes (by rw [bytes_length]; decide)⟩

def transferCfg : Cfg := { selector := some 0xa9059cbb, cdsize := some 68 }
def balanceOfCfg : Cfg := { selector := some 0x70a08231, cdsize := some 36 }

def transferFromCfg : Cfg := { selector := some 0x23b872dd, cdsize := some 100 }
def approveCfg : Cfg := { selector := some 0x095ea7b3, cdsize := some 68 }
def allowanceCfg : Cfg := { selector := some 0xdd62ed3e, cdsize := some 68 }
def transferTree : Tree := (exec transferCfg table.getOp table.jumpOk 600 .entry).toOption.getD .invalid
def transferFromTree : Tree :=
  (exec transferFromCfg table.getOp table.jumpOk 600 .entry).toOption.getD .invalid
def approveTree : Tree := (exec approveCfg table.getOp table.jumpOk 200 .entry).toOption.getD .invalid
def allowanceTree : Tree := (exec allowanceCfg table.getOp table.jumpOk 200 .entry).toOption.getD .invalid
def balanceOfTree : Tree := (exec balanceOfCfg table.getOp table.jumpOk 200 .entry).toOption.getD .invalid

set_option maxRecDepth 100000 in
theorem transfer_lifted :
    Lifted (exec transferCfg table.getOp table.jumpOk 600 .entry) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem balanceOf_lifted :
    Lifted (exec balanceOfCfg table.getOp table.jumpOk 200 .entry) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem transferFrom_lifted :
    Lifted (exec transferFromCfg table.getOp table.jumpOk 600 .entry) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem approve_lifted :
    Lifted (exec approveCfg table.getOp table.jumpOk 200 .entry) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem allowance_lifted :
    Lifted (exec allowanceCfg table.getOp table.jumpOk 200 .entry) = true := by
  decide +kernel

theorem transfer_lift :
    exec transferCfg table.getOp table.jumpOk 600 .entry = .ok transferTree ∧ transferTree.closed = true := by
  obtain ⟨t, ht, hcl⟩ := Lifted.ok transfer_lifted
  unfold transferTree
  rw [ht]
  exact ⟨rfl, hcl⟩

theorem balanceOf_lift :
    exec balanceOfCfg table.getOp table.jumpOk 200 .entry = .ok balanceOfTree ∧ balanceOfTree.closed = true := by
  obtain ⟨t, ht, hcl⟩ := Lifted.ok balanceOf_lifted
  unfold balanceOfTree
  rw [ht]
  exact ⟨rfl, hcl⟩

theorem transferFrom_lift :
    exec transferFromCfg table.getOp table.jumpOk 600 .entry = .ok transferFromTree ∧ transferFromTree.closed = true := by
  obtain ⟨t, ht, hcl⟩ := Lifted.ok transferFrom_lifted
  unfold transferFromTree
  rw [ht]
  exact ⟨rfl, hcl⟩

theorem approve_lift :
    exec approveCfg table.getOp table.jumpOk 200 .entry = .ok approveTree ∧ approveTree.closed = true := by
  obtain ⟨t, ht, hcl⟩ := Lifted.ok approve_lifted
  unfold approveTree
  rw [ht]
  exact ⟨rfl, hcl⟩

theorem allowance_lift :
    exec allowanceCfg table.getOp table.jumpOk 200 .entry = .ok allowanceTree ∧ allowanceTree.closed = true := by
  obtain ⟨t, ht, hcl⟩ := Lifted.ok allowance_lifted
  unfold allowanceTree
  rw [ht]
  exact ⟨rfl, hcl⟩

/-! ## Call data -/

theorem toNat_append (xs ys : Bytes) :
    Bytes.toNat (xs ++ ys) = Bytes.toNat xs * 256 ^ ys.length + Bytes.toNat ys := by
  induction xs with
  | nil => simp [Bytes.toNat, Bytes.toNat.go]
  | cons b xs ih =>
    rw [List.cons_append, Bytes.toNat_cons, Bytes.toNat_cons, ih, List.length_append, Nat.pow_add]
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem takeD_of_le {α : Type} (d : α) :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → List.takeD n xs d = xs.take n
  | 0, _, _ => rfl
  | n + 1, [], h => by simp at h
  | n + 1, x :: xs, h => by
    simp only [List.takeD, List.headD, List.tail, List.take]
    rw [takeD_of_le d n xs (by simp at h; omega)]

theorem sliceD_head (sel rest : Bytes) (hsel : sel.length = 4) (hrest : 28 ≤ rest.length) :
    List.sliceD (sel ++ rest) 0 32 0 = sel ++ rest.take 28 := by
  unfold List.sliceD
  rw [List.drop_zero, takeD_of_le 0 32 _ (by simp; omega), List.take_append, hsel,
    List.take_of_length_le (by omega)]

theorem selector_word (sel rest : Bytes) (hsel : sel.length = 4) (hrest : 28 ≤ rest.length) :
    Bytes.toU256 (List.sliceD (sel ++ rest) 0 32 0) >>> 224 = Nat.toU256 (Bytes.toNat sel) := by
  rw [sliceD_head sel rest hsel hrest]
  have hlen : (sel ++ rest.take 28).length = 32 := by simp [hsel]; omega
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, Bytes.toU256_toNat _ (by rw [hlen]), toNat_append, lit_toNat,
    Nat.shiftRight_eq_div_pow]
  have h28 : (rest.take 28).length = 28 := by simp; omega
  have hlt := Bytes.toNat_lt (rest.take 28)
  have hsel' := Bytes.toNat_lt sel
  rw [h28] at hlt ⊢
  rw [hsel] at hsel'
  rw [show (256 : Nat) ^ 28 = 2 ^ 224 by decide] at hlt
  rw [show (256 : Nat) ^ 4 = 2 ^ 32 by decide] at hsel'
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos 224), Nat.div_eq_of_lt hlt, Nat.add_zero]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans hsel' (by decide))).symm

theorem holds (sel : Bytes) (n : Nat) (hsel : sel.length = 4) (ctx : CallContext) (args : Bytes)
    (hargs : args.length = n) (hn : 28 ≤ n) (hcd : ctx.calldata = sel ++ args) :
    ({ selector := some (Bytes.toNat sel), cdsize := some (4 + n) } : Cfg).Holds ctx where
  features := fun _ h => by cases h
  selector := fun v hv => by
    cases hv
    rw [hcd]
    exact selector_word sel args hsel (by omega)
  cdsize := fun v hv => by
    cases hv
    rw [hcd, List.length_append, hsel, hargs]

/-- `transfer(address,uint256)`: for every call context running the deployed bytes with call
data `a9059cbb ‖ 64 bytes`, at any fork, with any world, caller, value and gas, and every frame
state at its first instruction, the frame's run is the lifted tree. -/
theorem transfer_run (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 64) (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = transferTree.run { ctx, store := storeOf ctx s } (strip s) :=
  run_entry transfer_lift.1 transfer_lift.2 ctx (hcode ▸ reads)
    (holds [0xa9, 0x05, 0x9c, 0xbb] 64 rfl ctx args hargs (by decide) hcd) s hs hm

/-- `balanceOf(address)`, likewise on call data `70a08231 ‖ 32 bytes`. -/
theorem balanceOf_run (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 32) (hcd : ctx.calldata = [0x70, 0xa0, 0x82, 0x31] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = balanceOfTree.run { ctx, store := storeOf ctx s } (strip s) :=
  run_entry balanceOf_lift.1 balanceOf_lift.2 ctx (hcode ▸ reads)
    (holds [0x70, 0xa0, 0x82, 0x31] 32 rfl ctx args hargs (by decide) hcd) s hs hm


/-- `transferFrom(address,address,uint256)` on call data `23b872dd ‖ 96 bytes`. -/
theorem transferFrom_run (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 96) (hcd : ctx.calldata = [0x23, 0xb8, 0x72, 0xdd] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = transferFromTree.run { ctx, store := storeOf ctx s } (strip s) :=
  run_entry transferFrom_lift.1 transferFrom_lift.2 ctx (hcode ▸ reads)
    (holds [0x23, 0xb8, 0x72, 0xdd] 96 rfl ctx args hargs (by decide) hcd) s hs hm

/-- `approve(address,uint256)` on call data `095ea7b3 ‖ 64 bytes`. -/
theorem approve_run (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 64) (hcd : ctx.calldata = [0x09, 0x5e, 0xa7, 0xb3] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = approveTree.run { ctx, store := storeOf ctx s } (strip s) :=
  run_entry approve_lift.1 approve_lift.2 ctx (hcode ▸ reads)
    (holds [0x09, 0x5e, 0xa7, 0xb3] 64 rfl ctx args hargs (by decide) hcd) s hs hm

/-- `allowance(address,address)` on call data `dd62ed3e ‖ 64 bytes`. -/
theorem allowance_run (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 64) (hcd : ctx.calldata = [0xdd, 0x62, 0xed, 0x3e] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = allowanceTree.run { ctx, store := storeOf ctx s } (strip s) :=
  run_entry allowance_lift.1 allowance_lift.2 ctx (hcode ▸ reads)
    (holds [0xdd, 0x62, 0xed, 0x3e] 64 rfl ctx args hargs (by decide) hcd) s hs hm

end Dreggference.Evm.Weth9
