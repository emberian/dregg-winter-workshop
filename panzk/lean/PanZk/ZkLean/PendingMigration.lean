-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.Arx
import PanZk.Zkvm.SbpfWordSem
import PanZk.ZkLean.ReflectiveSkewRatchet

/-!
The two asset rows of `agile/hidden.rs` and the checked sweep of `Held::after`.
The holder may contribute part of an inflow directly. Only the swept part has
already entered the ledger. Hashes, blinding and signatures retain the
interpretation of `AgileVerifierPending`.
-/

namespace PanZk.ZkLean.AgileVerifier.PendingMigration

open Dsig.Compiler.Arx
open PanZk.Zkvm.SbpfWordSem (bswap64)
open PanZk.ZkLean.VaultFloor (add_eq)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev Limb := BitVec 64

/-- Cell limbs are least significant first. Only the low limb may carry an amount. -/
structure AmountCell where
  lo : Limb
  hi₁ : Limb
  hi₂ : Limb
  hi₃ : Limb

def amountCell (x : Limb) : AmountCell := ⟨x, 0, 0, 0⟩

def AmountCell.read (c : AmountCell) : Option Limb :=
  if c.hi₁ = 0 ∧ c.hi₂ = 0 ∧ c.hi₃ = 0 then some c.lo else none

/-- The four little-endian words of the big-endian cell bytes for Circuit::cell. -/
def AmountCell.block (c : AmountCell) : Limb × Limb × Limb × Limb :=
  (bswap64 c.hi₃, bswap64 c.hi₂, bswap64 c.hi₁, bswap64 c.lo)

private theorem swap_zero : bswap64 (0 : Limb) = (0 : Limb) := by decide +kernel

theorem amount_block {c : AmountCell} {x : Limb} (h : c.read = some x) :
    c = amountCell x ∧ c.block = (0, 0, 0, bswap64 x) := by
  rcases c with ⟨lo, a, b, d⟩
  change (if a = 0 ∧ b = 0 ∧ d = 0 then some lo else none) = some x at h
  split at h
  · rename_i high
    obtain ⟨rfl, rfl, rfl⟩ := high
    cases h
    exact ⟨rfl, by simp only [AmountCell.block, swap_zero]⟩
  · contradiction

/-- The two AND rows in Circuit::sum after substituting the first row for ab. -/
def sumRows (x y c : Limb) : Prop :=
  ((x ^^^ y) &&& (c <<< 1)) = ((x &&& y) ^^^ c)

private theorem carry_form (x y c : Limb) : sumRows x y c ↔ carryOk x y c := by
  have z : ∀ i, (0 : BitVec 64).getLsbD i = false := by intro i; simp
  unfold sumRows carryOk
  constructor <;> intro h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;>
    have e := congrArg (fun z : Limb => z.getLsbD i) h <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, z] at e ⊢ <;>
    generalize x.getLsbD i = a, y.getLsbD i = b, c.getLsbD i = d, (c <<< 1).getLsbD i = l at e ⊢ <;>
    revert e <;> cases a <;> cases b <;> cases d <;> cases l <;> decide

/-- The last two rows compare the low sum and the carry out of bit 63. -/
def balanceRows (x i y o : Limb) : Prop :=
  ∃ a b, sumRows x i a ∧ sumRows y o b ∧
    x ^^^ i ^^^ (a <<< 1) = y ^^^ o ^^^ (b <<< 1) ∧ a.getLsbD 63 = b.getLsbD 63

private theorem top_bit {x i c : Limb} (h : carryOk x i c) :
    c.getLsbD 63 = decide (2^64 ≤ x.toNat + i.toNat) := by
  rw [carryOk_bits h 63 (by decide), BitVec.carry, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt i.isLt] <;> rfl

theorem balance_iff (x i y o : Limb) :
    balanceRows x i y o ↔ x.toNat + i.toNat = y.toNat + o.toNat := by
  constructor
  · rintro ⟨a, b, ha, hb, lo, hi⟩
    have ca := (carry_form _ _ _).mp ha
    have cb := (carry_form _ _ _).mp hb
    rw [carryOk_sum ca, carryOk_sum cb, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_add] at lo
    rw [top_bit ca, top_bit cb, decide_eq_decide] at hi
    have hx := x.isLt
    have hi' := i.isLt
    have hy := y.isLt
    have ho := o.isLt
    omega
  · intro eq
    have ca := carries_ok x i
    have cb := carries_ok y o
    refine ⟨_, _, (carry_form _ _ _).mpr ca, (carry_form _ _ _).mpr cb, ?_, ?_⟩
    · rw [carryOk_sum ca, carryOk_sum cb, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_add, eq]
    · rw [top_bit ca, top_bit cb, eq]

/-- Equal low sums alone would allow a whole word to disappear. A genuine
carry on both sides must still be accepted. -/
theorem carry_cases :
    balanceRows 0xffffffffffffffff#64 1 1 0xffffffffffffffff#64 ∧
    ¬ balanceRows 0xffffffffffffffff#64 1 0 0 ∧
    (amountCell 1991).block = (0, 0, 0, 0xc707000000000000#64) ∧
    (AmountCell.mk 1991 0 1 0).read = none := by
  simp only [balance_iff]
  decide +kernel

/-- One of the two assets. Balances are private words. Public amounts pass
through as_u64. The guard port is zero in the pair tapes below. -/
structure Asset where
  old : Limb
  next : Limb
  inn : AmountCell
  out : AmountCell
  inbox : Limb
  swept : Limb

def checkedSub (x y : Limb) : Option Limb :=
  if y.toNat ≤ x.toNat then some (x - y) else none

/-- Remaining inbox and fresh inflow. The signed ledger delta is fresh minus out. -/
def Asset.settle (a : Asset) : Option (Limb × Limb) := do
  let i ← a.inn.read
  let _ ← a.out.read
  let fresh ← checkedSub i a.swept
  let left ← checkedSub a.inbox a.swept
  return (left, fresh)

def Asset.Checked (a : Asset) (left fresh : Limb) : Prop :=
  a.settle = some (left, fresh) ∧ balanceRows a.old a.inn.lo a.next a.out.lo

theorem sub_iff (x y z : Limb) :
    checkedSub x y = some z ↔ x.toNat = z.toNat + y.toNat := by
  unfold checkedSub
  split
  · rw [Option.some.injEq, ← BitVec.toNat_inj, BitVec.toNat_sub]
    have hx := x.isLt
    have hy := y.isLt
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

theorem Asset.conserved {a : Asset} {left fresh : Limb} (h : a.Checked left fresh) :
    a.inn = amountCell a.inn.lo ∧ a.out = amountCell a.out.lo ∧
    a.inbox.toNat = left.toNat + a.swept.toNat ∧ a.inn.lo.toNat = fresh.toNat + a.swept.toNat ∧
    a.old.toNat + a.inbox.toNat + fresh.toNat = a.next.toNat + left.toNat + a.out.lo.toNat := by
  obtain ⟨s, b⟩ := h
  have eq := (balance_iff _ _ _ _).mp b
  simp only [settle, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at s
  obtain ⟨i, hi, o, ho, f, hf, l, hl, pairEq⟩ := s
  cases pairEq
  have ei := (amount_block hi).1
  have eo := (amount_block ho).1
  have el := (sub_iff _ _ _).mp hl
  have ef := (sub_iff _ _ _).mp hf
  rw [ei, eo] at eq ⊢
  exact ⟨rfl, rfl, el, ef, by simp only [amountCell] at eq ⊢; omega⟩

theorem sweep_refused (a : Asset)
    (short : a.inbox.toNat < a.swept.toNat ∨ a.inn.lo.toNat < a.swept.toNat) :
    a.settle = none := by
  cases h : a.settle with
  | none => rfl
  | some p =>
    simp only [Asset.settle, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, hi, _, _, f, hf, l, hl, _⟩ := h
    rw [(amount_block hi).1] at short
    simp only [amountCell] at short
    have el := (sub_iff _ _ _).mp hl
    have ef := (sub_iff _ _ _).mp hf
    omega

/-- The same four words used for conservation supply the private hash inputs
in chain layout and both tree layouts. -/
theorem hash_amounts (a b : Asset) :
    [a.old, b.old, a.next, b.next].map (fun x => (amountCell x).block) =
      [a.old, b.old, a.next, b.next].map (fun x => ((0 : Limb), (0 : Limb), (0 : Limb), bswap64 x)) := by
  simp only [amountCell, AmountCell.block, swap_zero]

/-- The opening is computed from the same four words as the two balance rows. -/
def opening (a b : Asset) (prior : Option Nat) (fresh : Nat) : Opening :=
  ⟨a.old.toNat, b.old.toNat, a.next.toNat, b.next.toNat, prior, fresh⟩

noncomputable def leg (I : Interp) (blind : Nat → Nat → Nat) (a b : Asset) (k ctx : Nat)
    (prior : Option Nat) (fresh : Nat) : PendingMigration :=
  let inn := pair a.inn.lo.toNat b.inn.lo.toNat
  let out := pair a.out.lo.toNat b.out.lo.toNat
  let mid := I.H (I.H a.old.toNat b.old.toNat) k
  let post := I.H (I.H a.next.toNat b.next.toNat) k
  ⟨wrap blind prior (I.H a.old.toNat (I.H b.old.toNat (I.H k 0))), blind fresh post, k, ctx, inn, out,
    dig I.H wallet.ports (I.H fresh ctx) mid post inn out⟩

theorem checked_move (I : Interp) (blind : Nat → Nat → Nat) (a b : Asset)
    (k ctx : Nat) (prior : Option Nat) (fresh : Nat) {l m u v : Limb}
    (ha : a.Checked l u) (hb : b.Checked m v)
    (sig : Signed I.sg k (leg I blind a b k ctx prior fresh).signedDigest) :
    let p := leg I blind a b k ctx prior fresh
    p.Opens I.H blind wallet.ports (opening a b prior fresh) ∧ Accepted I blind p ∧
    a.old.toNat + a.inbox.toNat + u.toNat = a.next.toNat + l.toNat + a.out.lo.toNat ∧
    b.old.toNat + b.inbox.toNat + v.toNat = b.next.toNat + m.toNat + b.out.lo.toNat := by
  intro p
  have op : p.Opens I.H blind wallet.ports (opening a b prior fresh) := by
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rw [add_eq, add_eq]; exact (balance_iff _ _ _ _).mp ha.2
    · rw [add_eq, add_eq]; exact (balance_iff _ _ _ _).mp hb.2
  exact ⟨op, ⟨⟨_, op⟩, sig⟩, (Asset.conserved ha).2.2.2.2, (Asset.conserved hb).2.2.2.2⟩

def sweep (x i inbox : Limb) : Asset := ⟨x, 0, amountCell i, amountCell (x + i), inbox, i⟩

theorem sweep_iff (x i inbox left : Limb) :
    (sweep x i inbox).Checked left 0 ↔
      inbox.toNat = left.toNat + i.toNat ∧ x.toNat + i.toNat < 2^64 := by
  simp only [Asset.Checked, sweep, Asset.settle, AmountCell.read, amountCell, and_self, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, balance_iff, BitVec.toNat_add]
  have self : checkedSub i i = some 0 := (sub_iff _ _ _).mpr (by simp)
  cases h : checkedSub inbox i with
  | none =>
    have ne : inbox.toNat ≠ left.toNat + i.toNat := fun e => by rw [(sub_iff _ _ _).mpr e] at h; contradiction
    simp [self, ne]
  | some r =>
    have eq := (sub_iff _ _ _).mp h
    simp [self, ← BitVec.toNat_inj]
    have hx := x.isLt
    have hi := i.isLt
    omega

theorem escrow_example :
    (sweep 1991 7 7).Checked 0 0 ∧ (sweep 77 2 2).Checked 0 0 ∧
    (sweep 1991 7 6).settle = none ∧ ¬ (sweep 0xffffffffffffffff#64 1 1).Checked 0 0 ∧
    (Asset.mk 10 13 (amountCell 5) (amountCell 2) 7 3).Checked 4 2 ∧
    (Asset.mk 10 13 (amountCell 5) (amountCell 2) 7 6).settle = none := by
  simp only [Asset.Checked, balance_iff]
  decide +kernel

#assert_std_axioms amount_block carry_form top_bit balance_iff carry_cases sub_iff Asset.conserved
  sweep_refused hash_amounts checked_move sweep_iff escrow_example

end PanZk.ZkLean.AgileVerifier.PendingMigration

namespace PanZk.ZkLean.ReflectiveSkewRatchet

open AgileVerifier PendingMigration

/-- A full sweep requires both checked subtractions and a representable withdrawal.
The signature authorizes precisely the digest used by the fourteen-copy exit. -/
theorem checked_sweep_exit (I : Interp) (blind : Nat → Nat → Nat)
    (a b u v x y l m : Limb) (k ctx fresh : Nat) (prior : Option Nat) (r s : Nat)
    (hx : x.toNat = l.toNat + u.toNat) (hy : y.toNat = m.toNat + v.toNat)
    (ha : a.toNat + u.toNat < 2^64) (hb : b.toNat + v.toNat < 2^64) :
    let mid := I.H (I.H a.toNat b.toNat) k
    let post := I.H (I.H 0 0) k
    let inn := pair u.toNat v.toNat
    let out := pair (a.toNat + u.toNat) (b.toNat + v.toNat)
    let d := dig I.H wallet.ports (I.H fresh ctx) mid post inn out
    I.sg k d r s = 1 →
      (sweep a u x).Checked l 0 ∧ (sweep b v y).Checked m 0 ∧
      Accepted I blind ⟨wrap blind prior (I.H a.toNat (I.H b.toNat (I.H k 0))), blind fresh post, k, ctx, inn, out, d⟩ ∧
      walletSteps = 14 := by
  intro mid post inn out d signed
  have exit := sweep_exit I blind a.toNat b.toNat u.toNat v.toNat k ctx fresh prior r s signed
  exact ⟨(sweep_iff _ _ _ _).mpr ⟨hx, ha⟩, (sweep_iff _ _ _ _).mpr ⟨hy, hb⟩, exit.1, rfl⟩

/-- The two-asset escrow fixture discharges the size and subtraction conditions. -/
theorem escrow_exit (I : Interp) (blind : Nat → Nat → Nat) (k ctx fresh : Nat) (prior : Option Nat)
    (r s : Nat) :
    let post := I.H (I.H 0 0) k
    let d := dig I.H wallet.ports (I.H fresh ctx) (I.H (I.H 1991 77) k) post (pair 7 2) (pair 1998 79)
    I.sg k d r s = 1 →
      (sweep 1991 7 7).Checked 0 0 ∧ (sweep 77 2 2).Checked 0 0 ∧
      Accepted I blind ⟨wrap blind prior (I.H 1991 (I.H 77 (I.H k 0))), blind fresh post, k, ctx, pair 7 2, pair 1998 79, d⟩ ∧
      walletSteps = 14 :=
  checked_sweep_exit I blind 1991 77 7 2 7 2 0 0 k ctx fresh prior r s rfl rfl (by decide) (by decide)

/-- Concrete signature relation for exercising the premise of the exit.
It accepts the digest itself as a witness. -/
private def fixture : Interp :=
  ⟨Nat.add, fun _ _ _ => 0, fun _ d r s => if r = d ∧ s = 0 then 1 else 0, fun _ _ => 0⟩

theorem escrow_signed :
    let post := fixture.H (fixture.H 0 0) 3
    let d := dig fixture.H wallet.ports (fixture.H 5 4) (fixture.H (fixture.H 1991 77) 3) post
      (pair 7 2) (pair 1998 79)
    fixture.sg 3 d d 0 = 1 ∧ fixture.sg 3 d d 1 ≠ 1 ∧
    (sweep 1991 7 7).Checked 0 0 ∧ (sweep 77 2 2).Checked 0 0 ∧
    Accepted fixture Nat.add ⟨wrap Nat.add (some 6) (fixture.H 1991 (fixture.H 77 (fixture.H 3 0))),
      5 + post, 3, 4, pair 7 2, pair 1998 79, d⟩ ∧ walletSteps = 14 := by
  intro post d
  have sig : fixture.sg 3 d d 0 = 1 := by simp [fixture]
  exact ⟨sig, by simp [fixture], escrow_exit fixture Nat.add 3 4 5 (some 6) d 0 sig⟩

#assert_std_axioms checked_sweep_exit escrow_exit escrow_signed

end PanZk.ZkLean.ReflectiveSkewRatchet
