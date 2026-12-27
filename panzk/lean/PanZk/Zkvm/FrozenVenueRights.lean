-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.StepWindOut

/-!
# The two unit counts of a share of a frozen venue

A quote reads a price from the committed books. A public holder takes the entire positive
cell under the id of the right and owner. A note takes its amount under its nullifier.
Both count against the same negative cell. The vault counts ids, the receipt program
counts units of each cell and lamports of each venue.

The argument below uses the price components read by the program, as StepWindOut
uses the price read by the committee vault. Decoding the committed bytes to those
components is checked on the emitted program against the engine.
-/

namespace PanZk.Zkvm.FrozenVenueRights
open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book
open StepRightsBook StepWindOut
set_option autoImplicit false

/-- One native component, with rounding before multiplication by the lot size. -/
structure Part where
  value : Nat
  scale : Nat
  lot : Nat

inductive Price where
  | cover (posted : Nat)
  | ladder (sold : Nat)
  | venue (base quote dealer fees patronage : Part)
  | dealer (leg q : Nat)

def Part.due (p : Part) (n : Nat) := n * p.value / p.scale * p.lot

def Price.worth : Price → Nat → Nat
  | .cover x, n | .ladder x, n => n * x
  | .dealer x q, n => (Part.mk x q 1).due n
  | .venue b q d f i, n => b.due n + q.due n + d.due n + f.due n + i.due n

theorem Part.round (p : Part) (a b : Nat) : p.due a + p.due b ≤ p.due (a + b) := by
  unfold due
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  by_cases h : p.scale = 0
  · simp [h]
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)).2
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem Price.round (p : Price) (a b : Nat) : p.worth a + p.worth b ≤ p.worth (a+b) := by
  cases p with
  | cover x | ladder x => simp [worth, Nat.add_mul]
  | dealer x q => exact Part.round _ _ _
  | venue l q d f i =>
    have hl := l.round a b
    have hq := q.round a b
    have hd := d.round a b
    have hf := f.round a b
    have hi := i.round a b
    simp only [worth]
    omega

/-- A collection of shares bounded by the issuer's counters can all be paid when
the book covers the whole debt. Rounding each holder separately cannot cost more. -/
theorem all_fit (prices : Dg → Price) {kinds : List Dg} (nd : kinds.Nodup)
    {debt : Dg → Nat} {cap : Nat} (rich : (kinds.map fun k => (prices k).worth (debt k)).sum ≤ cap)
    {cs : List Claim} (quoted : ∀ c ∈ cs, c.holder.vk ∈ kinds ∧ c.pay = (prices c.holder.vk).worth c.units)
    (counted : ∀ k ∈ kinds, (cs.map fun c => if k = c.holder.vk then c.units else 0).sum ≤ debt k) :
    total cs ≤ cap :=
  priced_cash (worth := fun k => (prices k).worth) (fun k => (prices k).round) nd rich
    (fun c m => ⟨(quoted c m).1, Nat.le_of_eq (quoted c m).2⟩) counted

variable {H : Comp} {Q : Asked} {s : L2State} {v : Vault} {home : Dg} {c : Claim}

/-- The record checks before a new share is counted. The list of marks is empty for
a public balance. The two earlier counts need not be equal. -/
structure Counts (H : Comp) (Q : Asked) (root home : Dg) (c : Claim) (used retired liability : Nat) : Prop where
  positive : 0 < c.units ∧ 0 < c.pay
  named : c.holder.vk ≠ Dg.zero
  registered : Registered H Q root c.holder.vk
  holder : ∃ R, Opens H Q root (slot (c.holder.key H)) R ∧
    (used + c.units : Int) ≤ rightsIn H c.holder R ∧ (c.marks = [] → (c.units : Int) = rightsIn H c.holder R)
  issuer : ∃ R, Opens H Q root (slot ((c.debt home).key H)) R ∧
    (liability : Int) = -rightsIn H (c.debt home) R
  fits : retired + c.units ≤ liability

theorem bounded (nb : ¬ Broken H Q) (u : Under H Q v s) {used retired liability : Nat}
    (t : Counts H Q v.root home c used retired liability) :
    (used + c.units : Int) ≤ c.holder.read H s ∧ (retired + c.units : Int) ≤ -(c.debt home).read H s ∧
    (c.marks = [] → used = 0 ∧ (c.units : Int) = c.holder.read H s) := by
  obtain ⟨R, o, a, whole⟩ := t.holder
  obtain ⟨S, p, b⟩ := t.issuer
  rw [open_sound (c := c.holder) nb u t.named t.registered o] at a whole
  rw [open_sound (c := c.debt home) nb u t.named t.registered p] at b
  have := t.fits
  exact ⟨a, by omega, fun h => ⟨by have := whole h; omega, whole h⟩⟩

/-- Once a whole cell has been counted, no second claim of any size can pass. -/
theorem spent (nb : ¬ Broken H Q) (u : Under H Q v s) {used retired liability : Nat}
    (t : Counts H Q v.root home c used retired liability) (whole : c.marks = []) {next : Claim}
    (same : next.holder = c.holder) {used' retired' liability' : Nat} (advanced : used + c.units ≤ used') :
    ¬ Counts H Q v.root home next used' retired' liability' := by
  intro t'
  have a := ((bounded nb u t).2.2 whole).2
  have b := (bounded nb u t').1
  rw [same] at b
  have := t'.positive.1
  omega

namespace Worked
open StepWindOut.Example

/-- A public holder and a pool, in the same ledger and under the same registry path. -/
theorem both :
    Counts comp asked root venueKey ofAlice 0 0 10 ∧ Counts comp asked root venueKey ofNote 0 4 10 ∧
    total claims ≤ lam (.vk venueAcc) := by
  have make (c : Claim) (m : c ∈ claims) (r : Nat) (h : r + c.units ≤ 10) :
      Counts comp asked root venueKey c 0 r 10 := by
    have own := held c m
    obtain ⟨reg, ⟨R, o, a⟩, _⟩ := open_cell sound under c.holder (by have := own.held; omega)
    obtain ⟨_, ⟨S, p, b⟩, _⟩ := open_cell sound under (c.debt venueKey) (by have := own.owed; omega)
    have vk : c.holder.vk = right := by
      simp only [claims, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> rfl
    have d : c.debt venueKey = debtCell := by simp only [Claim.debt, vk]; rfl
    have e : (c.units : Int) = c.holder.read comp issued := by
      simp only [claims, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact reads.2.2.1.symm
      · exact reads.2.2.2.symm
    refine ⟨own.positive, by rw [vk]; decide, reg, ⟨R, o, by omega, fun _ => e.trans a.symm⟩, ⟨S, p, ?_⟩, h⟩
    rw [b, d, reads.2.1]; omega
  refine ⟨make ofAlice (.head _) 0 (by decide), make ofNote (.tail _ (.head _)) 4 (by decide), ?_⟩
  exact all_fit (fun _ => .dealer 1 1) (kinds := [right]) (debt := fun _ => 10)
    (List.pairwise_singleton _ _) (by kernel_decide) (by kernel_decide) (by kernel_decide)

end Worked
#assert_std_axioms Price.round all_fit bounded spent Worked.both
end PanZk.Zkvm.FrozenVenueRights
