-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.HolographicEnv
import PanZk.ZkLean.KernelConsistencyBook
import PanZk.ZkLean.VaultFloorConsistency

/-!
# PanZk.ZkLean.HolographicVault — the treasury floor's pinned statement

`entries` are what a treasury's receiver publishes of `VaultFloorEnv.env`: all of its constants at levels `0` and `1`. The kernel decides that
each entry is true of that environment (`entries_ok`), so nothing in the pinned root is taken on trust: `vault_receiver_admits` goes from the
public output of an accepted run to Lean's `VaultAdmits` of the claim whose hash the receiver computed.
-/

namespace PanZk.ZkLean.HolographicVault

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound PanZk.ZkLean.HolographicEnv
open PanZk.ZkLean.KernelPrelude (k bitsE indexE)
open PanZk.ZkLean.VaultFloorEnv hiding entries
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc)
open PanZk.ZkLean.VaultFloor (FloorSpec Claim Bits bitsOf VaultAdmits)

set_option autoImplicit false

/-- The constants in the order they are declared: a block of a type, its constructors and its recursor stays together. -/
def order : List Nat :=
  List.range' 1 25 ++ List.range' 29 3 ++ List.range' 43 6 ++ List.range' 39 4 ++ List.range' 35 4 ++ List.range' 32 3 ++ List.range' 26 3 ++
    List.range' 49 11

/-- A receiver of this floor marks no constructor. -/
def entries : List EnvEntry := entriesOf (fun _ => 0#64) zeroOne env order

/-- **Every published entry is true of the floor's environment.** -/
theorem entries_ok : entriesOk env entries = true := by decide +kernel

/-- Canonical bodies of the published typing, delta and recursor leaves.
The statement covers the level and body hashes used by instantiated entries. -/
theorem published_body_ok (H : Sponge64) (env₀ env₁ : Env) (goal : Expr) (mode : BitVec 64)
    {en : EnvEntry} {lps : List Nat} {e : Expr} {bd : EnvBody}
    (mem : en ∈ entries) (body : KernelConsistencyBook.declarationBody en = some (lps, e, bd)) :
    (bd.canon H env₀ lps e).Ok H (· ∈ statementBlocks H env₀ env₁ entries goal mode) lps e := by
  have ok := entries_ok
  unfold entriesOk at ok
  have h := KernelConsistencyBook.checked_body_ok H env₀ (tableDepth entries.length)
    (BitVec.ofNat 64 entries.length) ((Bool.and_eq_true _ _).mp ok).1 mem body
  exact h.mono fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx)

/-- Every declared constant is published. -/
theorem order_covers : env.consts.all (fun ci => order.contains ci.name) = true := by decide +kernel

/-! ## The statement about any claim fits in words -/

theorem k_bounded {c : Nat} (h : c < 2 ^ 64) : exprBounded64 (k c) := ⟨h, fun _ hu => by cases hu⟩

theorem bitsE_bounded : ∀ b, exprBounded64 (bitsE b)
  | .nil => k_bounded (by decide)
  | .b0 b => ⟨k_bounded (by decide), bitsE_bounded b⟩
  | .b1 b => ⟨k_bounded (by decide), bitsE_bounded b⟩

theorem numE_bounded (n : Nat) : exprBounded64 (numE n) := ⟨k_bounded (by decide), bitsE_bounded _⟩

theorem indexE_bounded : ∀ n, exprBounded64 (indexE n)
  | 0 => k_bounded (by decide)
  | n + 1 => ⟨k_bounded (by decide), indexE_bounded n⟩

theorem wireE_bounded : ∀ w, exprBounded64 (wireE w)
  | .inp | .out => k_bounded (by decide)
  | .wit i => ⟨k_bounded (by decide), indexE_bounded i⟩
  | .lit n => ⟨k_bounded (by decide), numE_bounded n⟩

theorem gateE_bounded : ∀ g, exprBounded64 (gateE g)
  | .mul a b c | .add a b c => ⟨⟨⟨k_bounded (by decide), wireE_bounded a⟩, wireE_bounded b⟩, wireE_bounded c⟩

theorem gatesE_bounded : ∀ gs, exprBounded64 (gatesE gs)
  | .nil => k_bounded (by decide)
  | .cons g gs => ⟨⟨k_bounded (by decide), gateE_bounded g⟩, gatesE_bounded gs⟩

theorem goalE_bounded : ∀ cl, exprBounded64 (goalE cl)
  | .mk (.mk u n) (.mk rows gs) =>
    ⟨k_bounded (by decide), ⟨k_bounded (by decide), ⟨⟨k_bounded (by decide), numE_bounded u⟩, numE_bounded n⟩⟩,
      ⟨⟨k_bounded (by decide), numE_bounded rows⟩, gatesE_bounded gs⟩⟩

/-! ## The receiver -/

/-- The settled root a treasury's receiver compares with the public output of a proof about `cl`. -/
def vaultSettled (H : Sponge64) (cl : Claim) (mode : BitVec 64) : Hash256 :=
  settledRoot H (holographicEnvRoot H .empty entries) (tableDepth entries.length) (holographicGoalHash H .empty (goalE cl)) mode

/-- **An accepted run whose public output is `vaultSettled` admits the claim's circuit for its floor**, or exhibits a hash event
among its own blocks and those of the receiver's computation. -/
theorem vault_receiver_admits {H : Sponge64} {mem : Heap} {rec : SRec} (hsem : BookSem zkLeanSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) (cl : Claim)
    (hS : readHash4 mem rec.ret = vaultSettled H cl rec.arg1) :
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge zkLeanSemBook mem H x rec) ∧
      (HashEvent H (fun x => x ∈ blocks ∨ x ∈ statementBlocks H .empty .empty entries (goalE cl) rec.arg1) ∨ VaultAdmits cl) := by
  obtain ⟨blocks, hq, h⟩ := receiver_sound hsem hentry hok env .empty .empty entries entries_ok (goalE cl) (goalE_bounded cl) hS
  exact ⟨blocks, hq, h.imp_right fun ⟨_, ht⟩ => VaultFloorConsistency.vault_admits_below_three ht⟩

#assert_std_axioms entries_ok order_covers goalE_bounded vault_receiver_admits

end PanZk.ZkLean.HolographicVault
