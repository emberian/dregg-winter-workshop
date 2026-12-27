-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.PendingMigration
import Dsig.Compiler.SlabSupercompileCodec
import PanZk.ZkLean.SlbcUpgrade

/-!
The holder's offline exit. The two balances and the two complete inboxes
are inputs to the holder's local SLBC run. "Public" here means the interface
between that run and the wallet. Only the outflows, inbox and blinded roots
are used by the ledger. No unblinded balance is added to the proof wire.

The first layout routes the first payout through an intermediate word. In
the second, both sums land directly on their ports. The carry-out rows
matter even though the SLRN schedule needs only the two low sums.
-/

namespace PanZk.ZkLean.SlbcEscrow

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabSupercompile (Same Weights Pass replay replay_same costOf)
open SkewRatchetBounty
open AgileVerifier AgileVerifier.PendingMigration

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def routed : Kernel :=
  ⟨⟨{ numWords := 7, pubIoWords := [0,1,2,3,4,5],
       andRows := addNoOverflowRows 0 2 6 ++ addNoOverflowRows 1 3 5 ++
         [.eqLin (.word 4) (.word 6)] }, []⟩,
    4, [0,1,2,3], [.sum 6 0, .sum 5 2, .row 4 4]⟩

def ports : Kernel :=
  ⟨⟨{ numWords := 6, pubIoWords := [0,1,2,3,4,5],
       andRows := addNoOverflowRows 0 2 4 ++ addNoOverflowRows 1 3 5 }, []⟩,
    4, [0,1,2,3], [.sum 4 0, .sum 5 2]⟩

def weights : Weights := ⟨16, 4, 1, 8⟩

theorem isDirect : ports.direct noFns = true :=
  direct_of_checkL (l := [5,4,0,1,2,3]) (by decide +kernel) (by decide) (by decide) (by decide)

theorem routed_direct : routed.direct noFns = true :=
  direct_of_checkL (l := [4,5,6,0,1,2,3]) (by decide +kernel) (by decide) (by decide) (by decide)

private theorem rows (w : Nat → Limb) :
    (∀ r ∈ ports.circuit.base.andRows, r.Sat w) ↔
      (w 0).toNat + (w 2).toNat = (w 4).toNat ∧
      (w 1).toNat + (w 3).toNat = (w 5).toNat := by
  unfold ports
  rw [forall_mem_append', addNoOverflowRows_sat_iff, addNoOverflowRows_sat_iff]

/-- Substitute the equality at row four for the intermediate sum.
Compaction drops exactly wire six. -/
def explanation : List Pass := [.subst [(6, .row 4)]]

theorem replayed : replay routed.circuit explanation = some ports.circuit := by rfl

theorem equivalent : Same routed.circuit ports.circuit :=
  replay_same (c := routed.circuit) rfl replayed

def slbc (k : Kernel) : ByteArray := encodeSlabCircuitSlbc k.circuit.base

def locations : List (Nat × Nat) := [(0,0), (1,1), (2,2), (3,3)]

def slrn (k : Kernel) : ByteArray := encodeRun k.circuit locations k.order

/-- One pass, tag zero, one fact, wire six, source row four. -/
def passes : ByteArray := ⟨#[1,0,0,0, 0,0,0,0, 1,0,0,0, 6,0,0,0, 0,0,0,0, 4,0,0,0]⟩

open Dsig.Compiler.SlabSupercompileCodec Dsig.Compiler.SlabCircuit.Slbc in
/-- The receiver reads the very bytes supplied to the holder. Neither
an extra input nor an alternative schedule is needed. -/
theorem emitted :
    whole order (slrn routed) = some (locations, routed.order) ∧
    checkUpgradeExact 4 locations (slbc routed) (slbc ports) (slrn ports) passes =
      some (costOf routed.circuit, costOf ports.circuit) := by
  have old : decodeSlabCircuitSlbc (slbc routed) = some routed.circuit.base :=
    decodeSlabCircuitSlbc_encode _ (by decide +kernel)
  have new : decodeSlabCircuitSlbc (slbc ports) = some ports.circuit.base :=
    decodeSlabCircuitSlbc_encode _ (by decide +kernel)
  have ho : whole order (slrn ports) = some (locations, ports.order) := by decide +kernel
  have hp : whole (do many pass (← u32)) passes = some explanation := by rfl
  have hr : (Circuit.mk ports.circuit.base []).runOkFast (fun _ => none)
      (locations.map Prod.fst) ports.order = true := by
    have h := isDirect
    simp only [Kernel.direct, Bool.and_eq_true] at h
    exact h.1.1
  have rep : replay ⟨routed.circuit.base, []⟩ explanation = some ⟨ports.circuit.base, []⟩ := replayed
  refine ⟨by decide +kernel, ?_⟩
  simp [checkUpgradeExact, checkUpgradeFrom, checkUpgrade, ho, hp, old, new, rep, hr,
    show routed.circuit.base.blocks = [] from rfl, show inputsOk 4 ports.circuit.base locations = true from rfl]
  exact ⟨rfl, rfl⟩

/-- A finder may replace the routed layout at a saving of four cost units. -/
theorem improvement : SkewParetoRatchet weights noFns routed ports 4 ∧
    routed.cost weights = ports.cost weights + 4 :=
  ⟨⟨by decide, by decide +kernel, by decide, rfl, equivalent, isDirect⟩, by decide +kernel⟩

/-- An account which opted into this exact pair of layouts. The migration
leaves every root untouched until the holder acts. Its reward is the
four-unit decrease in SLBC weight, capped by the remaining bounty. -/
theorem defer_and_pay (I : Interp) (r : Nat) (vk : Kernel → SkewRatchetBounty.Digest)
    (finder : SkewRatchetBounty.Digest) (principal bounty reward : Nat) :
    let s : Contract := ⟨routed, principal, bounty⟩
    Run' I wallet ⟨directImpl, directImpl, r⟩ [] ⟨treeImpl, directImpl, r⟩ ∧
    Equivalent wallet directImpl treeImpl chainToTree ∧
    ∃ cert, admitReifiedSkewRatchet? weights noFns ⟨2, 52⟩
        (⟨4, equivalent, finder⟩ : ReifiedSkewCandidate routed ports) = some cert ∧
      Taken (fun c => checks vk cert c = true) vk s ports finder 4 ∧
      Leg weights noFns ⟨2, 52⟩ reward s (.improve ports finder 4)
        ⟨ports, principal, bounty - min bounty (reward * 4)⟩ ∧
      ∀ sponsor, (Move.improve ports finder 4).credit reward sponsor s =
        some (finder, min bounty (reward * 4)) := by
  intro s
  refine ⟨defer_any_root (mg := toTree) tree_admits chain_tree_equivalent rfl rfl chain_to_tree r,
    chain_tree_equivalent, ?_⟩
  have ok : checkSyntax weights noFns ⟨2,52⟩ routed ports 4 = true :=
    checkSyntax_iff.2 ⟨by decide, improvement.1.cost_strict, by decide, rfl,
      by decide, by decide +kernel, isDirect⟩
  obtain ⟨cert, admitted, claim⟩ := claimed_of_checkSyntax
    (⟨4, equivalent, finder⟩ : ReifiedSkewCandidate routed ports) ok vk
  refine ⟨cert, admitted, (checks_iff _ _ _).mpr claim, ?_, fun _ => rfl⟩
  have step := Leg.improve (s := s) (reward := reward) ports cert
  have hf : cert.cand.finder = finder := claim.1
  have hd : cert.cand.drop = 4 := claim.2.2.2
  rw [hf, hd] at step
  exact step

private theorem noCalls : FnOk ports.circuit noFns := by
  intro _ _ _ h
  cases h

theorem unique {p q : List Limb} {w v : Nat → Limb}
    (a : ports.circuit.Sat p w) (b : ports.circuit.Sat q v)
    (given : ∀ i, i < 4 → p[i]? = q[i]?) :
    p = q ∧ ∀ i, i < 6 → w i = v i :=
  outputs_determined noCalls isDirect a b given

/-- No existential choice is needed to build even the first witness. -/
def values (a b x y : Limb) : Nat → Limb
  | 0 => a
  | 1 => b
  | 2 => x
  | 3 => y
  | 4 => a + x
  | 5 => b + y
  | _ => 0

theorem construct (a b x y : Limb) (ha : a.toNat + x.toNat < 2^64)
    (hb : b.toNat + y.toNat < 2^64) :
    let p := [a,b,x,y,a+x,b+y]
    let w := values a b x y
    ports.circuit.Sat p w ∧
    ∀ w₀, ports.Given p w₀ → ∀ i, i < 6 → ports.circuit.run noFns ports.order w₀ i = w i := by
  intro p w
  have sat : ports.circuit.Sat p w := by
    refine sat_rows _ rfl rfl rfl rfl ?_ ((rows w).mpr ?_) (by intro _ h; cases h)
    · intro j hj h
      change j < 6 at h
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · change a.toNat + x.toNat = (a+x).toNat ∧ b.toNat + y.toNat = (b+y).toNat
      rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      exact ⟨rfl,rfl⟩
  exact ⟨sat, fun _ h => owner_runs noCalls isDirect sat h⟩

/-- A wallet proof checks four rows in the larger private relation under
the wire assignment ρ. No separate public opening of the first two wires
is needed. The signature is over the computed outputs. -/
theorem sweep_exit (I : Interp) (blind : Nat → Nat → Nat)
    (ρ : Nat → Nat) (outer : Nat → Limb)
    (sat : ∀ row ∈ ports.circuit.base.andRows.map (renRow ρ), row.Sat outer)
    (k ctx fresh : Nat) (prior : Option Nat) (r s : Nat) :
    let w := fun i => outer (ρ i)
    let a := w 0
    let b := w 1
    let x := w 2
    let y := w 3
    let inn := pair x.toNat y.toNat
    let out := pair (w 4).toNat (w 5).toNat
    let mid := I.H (I.H a.toNat b.toNat) k
    let post := I.H (I.H 0 0) k
    let d := dig I.H wallet.ports (I.H fresh ctx) mid post inn out
    I.sg k d r s = 1 →
      (sweep a x x).Checked 0 0 ∧ (sweep b y y).Checked 0 0 ∧
      Accepted I blind ⟨wrap blind prior (I.H a.toNat (I.H b.toNat (I.H k 0))),
        blind fresh post, k, ctx, inn, out, d⟩ ∧ ReflectiveSkewRatchet.walletSteps = 14 := by
  intro w
  obtain ⟨ha, hb⟩ := (rows w).mp fun row h =>
    (renRow_sat ρ row outer).mp (sat _ (List.mem_map.2 ⟨row, h, rfl⟩))
  dsimp only
  rw [← ha, ← hb]
  exact ReflectiveSkewRatchet.checked_sweep_exit I blind (w 0) (w 1) (w 2) (w 3)
    (w 2) (w 3) 0 0 k ctx fresh prior r s (by simp) (by simp)
    (ha.symm ▸ (w 4).isLt) (hb.symm ▸ (w 5).isLt)

#assert_std_axioms isDirect routed_direct replayed equivalent emitted improvement defer_and_pay unique construct sweep_exit

end PanZk.ZkLean.SlbcEscrow

namespace PanZk.ZkLean.SlbcEscrow.Inbox

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets

/-- The sign bit of word `i` is clear: a gain that is a credit. -/
def credit (i : Nat) : SlabAndRow :=
  ⟨.word i, .const 0x8000000000000000#64, .zero⟩

/-- The public inbox of the escrow as a payment program: the four sum rows of `ports` and two credit rows.
The first fourteen public positions are the transaction, nonce, slot,
account and ledger. Both gains precede the two old and two new totals.
`SlbcEscrowPort.payment` says what an accepted leg of it shows. -/
def inbox : SlabCircuit :=
  { numWords := 20
    pubIoWords := [6,7,8,9,10,11,12,13,14,15,16,17,18,19,2,3,0,1,4,5]
    andRows := ports.circuit.base.andRows ++ [credit 2, credit 3] }

/-- The bytes that the runtime's deposit program loads. -/
def bytes : ByteArray := encodeSlabCircuitSlbc inbox

end PanZk.ZkLean.SlbcEscrow.Inbox

namespace PanZk.ZkLean.SlbcEscrow.Proofs

open PanZk.ZkLean.SlbcUpgradeFloor
open PanZk.ZkLean.VkRefinement (add)
open PanZk.ZkLean.VkRefinement.Proofs (symm succ_add)
open PanZk.ZkLean.VaultFloor (Bits num)
open PanZk.ZkLean.WordRatchetFloor (cons modulus)
open PanZk.ZkLean.ParetoRatchetFloor (Le Lt)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

noncomputable section

local notation "Z" => Nat.zero
local notation "S" => Nat.succ
local notation "n1" => S Z
local notation "n2" => S n1
local notation "n3" => S n2
local notation "n4" => S n3
local notation "n5" => S n4
local notation "n6" => S n5
local notation "inputs" => Pins.cons Z (Pins.cons n1 (Pins.cons n2 (Pins.cons n3 Pins.nil)))
local notation "outputs" => Pins.cons n4 (Pins.cons n5 Pins.nil)
local notation "sums" => Gates.cons (Gate.tot Z n2 n4) (Gates.cons (Gate.tot n1 n3 n5) Gates.nil)
local notation "firstSum" => Poly.add (Poly.at Z) (Poly.at n2)
local notation "secondSum" => Poly.add (Poly.at n1) (Poly.at n3)
local notation "payouts" => Rel.and (Rel.eq firstSum (Poly.at n4)) (Rel.eq secondSum (Poly.at n5))


/-- A request is admissible precisely when each sum plus one is at most 2^64.
Spell the bound as two halves so each literal fits the receiver's u64. -/
theorem fits (s m : Nat) (h : Le (S s) m) : Lt s m :=
  Exists.rec (motive := fun _ => Lt s m)
    (fun d hd => Exists.intro d (PanZk.ZkLean.VkRefinement.Proofs.trans (symm (succ_add s d)) hd)) h

theorem keeps (m : Nat) : Keeps m payouts inputs outputs sums :=
  fun _ _ h => And.rec (fun a r => And.rec (fun b _ =>
    And.rec (fun _ ha => And.rec (fun _ hb => And.intro ha hb) b) a) r) h

theorem serves (half : Bits) :
    Serves (add (num half) (num half))
      (Rel.and (Rel.le (Poly.add firstSum (Poly.num (.b1 .nil))) (Poly.add (Poly.num half) (Poly.num half)))
      (Rel.le (Poly.add secondSum (Poly.num (.b1 .nil))) (Poly.add (Poly.num half) (Poly.num half)))) inputs sums :=
  fun p _ q => And.rec (motive := fun _ => Exists (fun w : Nat → Nat =>
      And (sat (add (num half) (num half)) w sums) (reads w inputs p)))
    (fun ha hb =>
      Exists.intro (cons (p Z) (cons (p n1) (cons (p n2) (cons (p n3)
        (cons (add (p Z) (p n2)) (cons (add (p n1) (p n3)) zeros))))))
        (And.intro
          (And.intro (And.intro (fits (add (p Z) (p n2)) _ ha) rfl)
            (And.intro (And.intro (fits (add (p n1) (p n3)) _ hb) rfl) True.intro))
          (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl True.intro)))))) q

theorem schedule : runs outputs n6 sums (known inputs) :=
  And.intro (Exists.intro Z rfl) (And.intro (Exists.intro n2 rfl)
    (And.intro (Exists.intro n2 rfl) (And.intro (Exists.intro n4 rfl)
      (And.intro
        (And.intro (Exists.intro Z rfl) (And.intro (Exists.intro n1 rfl)
          (And.intro (Exists.intro n5 rfl) (And.intro (Exists.intro n4 rfl)
            (And.intro (Exists.intro n3 rfl) (And.intro (Exists.intro n2 rfl) True.intro))))))
        (And.intro (Exists.intro n1 rfl) (And.intro (Exists.intro Z rfl) True.intro))))))

local notation "two63" => (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (
  Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (
  Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (
  Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (
  Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (
  Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (
  Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (
  Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b0 (Bits.b1 Bits.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
local notation "upper" => Poly.add (Poly.num two63) (Poly.num two63)

/-- The closed claim for the existing SlbcUpgradeFloor environment. -/
theorem exit : SlbcAdmits (Claim.mk (Ident.mk (Rel.and (Rel.le (Poly.add firstSum (Poly.num (.b1 .nil))) (upper))
      (Rel.le (Poly.add secondSum (Poly.num (.b1 .nil))) (upper))) payouts) n5
    (Offer.mk inputs outputs n6 sums)) :=
  And.intro (keeps modulus) (And.intro (serves two63)
    (And.intro schedule (Exists.intro Z rfl)))

/-- The public theorem is about the rows embedded in the hidden payment.
The budget is the length of the routed circuit before substitution. -/
theorem exit_kernel :
    SlbcUpgrade.circuit (.mk inputs outputs n6 sums) = ports.circuit.base ∧
    SlbcUpgrade.Admitted
      (Ident.mk (Rel.and (Rel.le (Poly.add firstSum (Poly.num (.b1 .nil))) upper)
        (Rel.le (Poly.add secondSum (Poly.num (.b1 .nil))) upper)) payouts)
      (SlbcUpgrade.rowCount routed.circuit.base) (.mk inputs outputs n6 sums) ∧
    SlbcUpgrade.rowCount ports.circuit.base < SlbcUpgrade.rowCount routed.circuit.base :=
  ⟨rfl, ⟨exit, SlbcUpgrade.litsSmall_of_check (gs := SlbcUpgrade.list sums) rfl⟩, SlbcUpgrade.cheaper exit⟩

end
#assert_std_axioms exit exit_kernel
end PanZk.ZkLean.SlbcEscrow.Proofs
