-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.HolographicEnv
import PanZk.ZkLean.RatchetFloorConsistency

/-!
# PanZk.ZkLean.HolographicRatchet — the pinned statement of an improvement

`entries` are what whoever pays for improvements publishes of `RatchetFloorEnv.env`: all of its constants at levels `0` and `1`. The kernel decides that each entry is true of that environment
(`entries_ok`). `improvement_receiver`: an accepted run whose public output is `improvementSettled`, of a circuit, its successor and the bits of a finder's address, makes Lean's `Ratchets` of the
two circuits true, or exhibits a hash event. `improvement_scoped` is the same with the blocks that the run hashed given, for a book that has the kernel's inside it.
-/

namespace PanZk.ZkLean.HolographicRatchet

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound PanZk.ZkLean.HolographicEnv
open PanZk.ZkLean.KernelPrelude (k bitsE indexE)
open PanZk.ZkLean.RatchetFloorEnv hiding entries
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc)
open PanZk.ZkLean.VaultFloor (Bits bitsOf)
open PanZk.ZkLean.ParetoRatchetFloor (Step Ratchets)

set_option autoImplicit false

/-- The constants in the order they are declared: a block of a type, its constructors and its recursor stays together. -/
def order : List Nat :=
  List.range' 1 25 ++ List.range' 40 6 ++ List.range' 36 4 ++ List.range' 32 4 ++ List.range' 29 3 ++ List.range' 26 3 ++ List.range' 46 20

/-- A receiver of an improvement marks no constructor. -/
def entries : List EnvEntry := entriesOf (fun _ => 0#64) zeroOne env order

/-- **Every published entry is true of the environment of `Ratchets`.** -/
theorem entries_ok : entriesOk env entries = true := by decide +kernel

/-- Every declared constant is published. -/
theorem order_covers : env.consts.all (fun ci => order.contains ci.name) = true := by decide +kernel

/-! ## The statement about any circuits and any finder fits in words -/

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

theorem circuitE_bounded : ∀ d, exprBounded64 (circuitE d)
  | .mk rows gs => ⟨⟨k_bounded (by decide), numE_bounded rows⟩, gatesE_bounded gs⟩

theorem goalE_bounded : ∀ s, exprBounded64 (goalE s)
  | .mk a b => ⟨k_bounded (by decide), ⟨k_bounded (by decide), circuitE_bounded a⟩, circuitE_bounded b⟩

theorem address_bounded (f : List Bool) : exprBounded64 (names.address f) := by
  rw [RatchetFloorConsistency.address_eq]; exact bitsE_bounded _

theorem namedE_bounded (s : Step) (f : List Bool) : exprBounded64 (namedE s f) :=
  ⟨⟨k_bounded (by decide), goalE_bounded s⟩,
    ⟨⟨⟨by decide, fun u hu => by rw [List.mem_singleton.1 hu]; exact trivial⟩, k_bounded (by decide)⟩, address_bounded f⟩, address_bounded f⟩

/-! ## The receiver -/

/-- The environment root that a contract's terms name, and the depth of its table. -/
def envRoot (H : Sponge64) : Digest48 := holographicEnvRoot H .empty entries
def envDepth : Nat := tableDepth entries.length

/-- The settled root whoever pays compares with the public output of a proof that `f` found the step `s`. -/
def improvementSettled (H : Sponge64) (s : Step) (f : List Bool) (mode : BitVec 64) : Hash256 :=
  settledRoot H (envRoot H) envDepth (holographicGoalHash H .empty (namedE s f)) mode

theorem improvement_scoped {H : Sponge64} {mem : Heap} {rec : SRec} {blocks : List Block64} (hsem : BookSem zkLeanSemBook mem (ScopedSemSponge H (· ∈ blocks)) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) (s : Step) (f : List Bool) (hS : readHash4 mem rec.ret = improvementSettled H s f rec.arg1) :
    HashEvent H (fun x => x ∈ blocks ∨ x ∈ statementBlocks H .empty .empty entries (namedE s f) rec.arg1) ∨ Ratchets s :=
  (receiver_scoped hsem hentry hok env .empty .empty entries entries_ok (namedE s f) (namedE_bounded s f) hS).imp_right fun ⟨_, ht⟩ =>
    RatchetFloorConsistency.named_below_three ht

/-- **An accepted run whose public output is `improvementSettled` makes `Ratchets` of the two circuits true**, or exhibits a hash event among its own blocks and those of the receiver's computation. -/
theorem improvement_receiver {H : Sponge64} {mem : Heap} {rec : SRec} (hsem : BookSem zkLeanSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) (s : Step) (f : List Bool) (hS : readHash4 mem rec.ret = improvementSettled H s f rec.arg1) :
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge zkLeanSemBook mem H x rec) ∧
      (HashEvent H (fun x => x ∈ blocks ∨ x ∈ statementBlocks H .empty .empty entries (namedE s f) rec.arg1) ∨ Ratchets s) := by
  obtain ⟨blocks, hq, hscoped⟩ := bookSem_extract_spongeQueries hsem
  exact ⟨blocks, hq, improvement_scoped hscoped hentry hok s f hS⟩

#assert_std_axioms entries_ok order_covers namedE_bounded improvement_scoped improvement_receiver

end PanZk.ZkLean.HolographicRatchet
