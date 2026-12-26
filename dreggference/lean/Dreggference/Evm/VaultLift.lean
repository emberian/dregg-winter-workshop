-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Lift
import Dreggference.Evm.SymSimp
import Dreggference.Evm.VaultCode
import Dsig.Tactics.StdAxioms

/-!
# The DreggFi vault's view calls, lifted from its emitted bytes

The vault's five storage views (`knownRoots`, `rootTimestamp`, `targetChainFilled`,
`nullifiers`, `vaultLiability`) lifted by `exec` from the 18,306 emitted bytes in `VaultCode`,
with no use of the contract's source. `view_run` states, for each, that `Jaune.Frame.run` from the
first byte is the lifted tree, on any fork with `SHL`/`SHR`/`SAR` and `PUSH0`; `view_rel` that it is
the simplified two-path relation (no value sent: return the stored word or its flag; else revert
with the vault's four-byte error).

This supersedes the unverified straight-line reader of `Lift.lift` for these views, and the
SemVM book written by hand for them (`research/evm-read/EvmReadEmit.lean`, deleted).
-/

namespace Dreggference.Evm.Vault
open Jaune Dreggference.Evm.Sym Dreggference.Evm.Weth9
set_option autoImplicit false

def code : ByteArray := ⟨⟨VaultCode.bytes⟩⟩

def table : Code := Code.ofBytes 15 VaultCode.bytes

set_option maxRecDepth 100000 in
theorem bytes_length : VaultCode.bytes.length = 18306 := by rfl

theorem reads : Reads code table.getOp table.jumpOk :=
  ⟨Code.getOp_eq 15 VaultCode.bytes (by rw [bytes_length]; decide),
   Code.jumpable 15 VaultCode.bytes (by rw [bytes_length]; decide)⟩

/-- The five views: name and selector. -/
def views : List (String × Nat) :=
  [("knownRoots", 0x4e73da7d), ("rootTimestamp", 0xf63f7d8b), ("targetChainFilled", 0xed5944f2),
   ("nullifiers", 0x2997e86b), ("vaultLiability", 0x84bbf259)]

def cfgOf (sel : Nat) : Cfg :=
  { features := [.shifts, .push0], selector := some sel, cdsize := some 36 }

def treeOf (sel : Nat) : Tree :=
  (exec (cfgOf sel) table.getOp table.jumpOk 4000 .entry).toOption.getD .invalid

-- Keep the lift and its census in one kernel check so both can share the decoded
-- table and the execution of each selector.
set_option maxRecDepth 100000 in
private theorem views_checked :
    views.all (fun v => Lifted (exec (cfgOf v.2) table.getOp table.jumpOk 4000 .entry)) = true ∧
    views.all (fun v => (treeOf v.2).simp.census ==
      { charges := 3, sloads := 1, sstores := 0, logs := 0, branches := 1, leaves := 2 }) = true := by
  decide +kernel

theorem views_lift : views.all (fun v => Lifted (exec (cfgOf v.2) table.getOp table.jumpOk 4000 .entry))
    = true := views_checked.1

theorem lift_of_mem {v : String × Nat} (hv : v ∈ views) :
    exec (cfgOf v.2) table.getOp table.jumpOk 4000 .entry = .ok (treeOf v.2) ∧
      (treeOf v.2).closed = true := by
  obtain ⟨t, ht, hcl⟩ := Lifted.ok (List.all_eq_true.mp views_lift v hv)
  unfold treeOf
  rw [ht]
  exact ⟨rfl, hcl⟩

theorem holdsView (sel4 : Bytes) (hsel : sel4.length = 4) (ctx : CallContext) (args : Bytes)
    (hargs : args.length = 32) (hcd : ctx.calldata = sel4 ++ args)
    (hshifts : ctx.block.rules.opcodes.shifts = true) (hpush0 : ctx.block.rules.opcodes.push0 = true) :
    (cfgOf (Bytes.toNat sel4)).Holds ctx where
  features := fun f hf => by
    simp only [cfgOf, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hshifts
    · exact hpush0
  selector := (holds sel4 32 hsel ctx args hargs (by decide) hcd).selector
  cdsize := fun v hv => by
    cases hv
    rw [hcd, List.length_append, hsel, hargs]

/-- **Each vault view runs as its lifted tree**, from the first byte of the emitted bytes. -/
theorem view_run {v : String × Nat} (hv : v ∈ views) (ctx : CallContext) (hcode : ctx.code = code)
    (sel4 : Bytes) (hsel : sel4.length = 4) (hselv : Bytes.toNat sel4 = v.2)
    (args : Bytes) (hargs : args.length = 32) (hcd : ctx.calldata = sel4 ++ args)
    (hshifts : ctx.block.rules.opcodes.shifts = true) (hpush0 : ctx.block.rules.opcodes.push0 = true)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = (treeOf v.2).run { ctx, store := storeOf ctx s } (strip s) := by
  have h := holdsView sel4 hsel ctx args hargs hcd hshifts hpush0
  rw [hselv] at h
  exact run_entry (lift_of_mem hv).1 (lift_of_mem hv).2 ctx (hcode ▸ reads) h s hs hm

/-- The same, as the simplified relation. -/
theorem view_rel {v : String × Nat} (hv : v ∈ views) (ctx : CallContext) (hcode : ctx.code = code)
    (sel4 : Bytes) (hsel : sel4.length = 4) (hselv : Bytes.toNat sel4 = v.2)
    (args : Bytes) (hargs : args.length = 32) (hcd : ctx.calldata = sel4 ++ args)
    (hshifts : ctx.block.rules.opcodes.shifts = true) (hpush0 : ctx.block.rules.opcodes.push0 = true)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = (treeOf v.2).simp.run { ctx, store := storeOf ctx s } (strip s) :=
  (view_run hv ctx hcode sel4 hsel hselv args hargs hcd hshifts hpush0 s hs hm).trans
    (Tree.run_simp _ _ _).symm

/-- Every view becomes two paths with three gas charges and one storage read. -/
example : views.all (fun v => (treeOf v.2).simp.census ==
    { charges := 3, sloads := 1, sstores := 0, logs := 0, branches := 1, leaves := 2 }) = true := views_checked.2

#assert_std_axioms view_run view_rel

end Dreggference.Evm.Vault
