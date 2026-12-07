module
import Qsag.Tactic.AssuranceKit

/-!
# Partitioned Bounded Counters: an Escrow Split into Coordination-Free Silo Slices

"An agent's total computation budget is split across silos using bounded counters ... even f
Byzantine silos cannot overspend the agent's true balance." (`PYANA_DESIGN.md:152-158`)

`balance ≥ 0` is not invariant-confluent: two debits that are each safe can overdraw together.
Partitioning makes it local. A parent escrow of budget `B` is split into slices
`(silo i, cap i)` drawn from its unallocated remainder, so `Σ cap ≤ B` holds by construction. A
silo then spends `δ` against its own counter whenever `spent + δ ≤ cap`; that decision reads and
writes only its own slice (`spend_frame`, `spend_decided_locally`), touches neither the parent
remainder nor any other slice, and commutes with every other silo's spends (`spend_comm`). A
slice is closed by reclaim: the parent settles a claimed spend `paid ≤ cap` and takes back
exactly `cap - paid` (`reclaim_returns_exact`).

Main results:
* `reachable_inv`: from `Book.init k B`, every trace of splits, local spends and reclaims with
  arbitrary arguments keeps `remaining + Σ committed = B` and every slice within its cap.
* `byzantine_payout_le_budget`: whatever each silo claims at settlement (any `claims : Nat → Nat`,
  so up to `k - 1`, or all `k`, silos may lie), the total the parent can pay over live and
  closed slices is at most `B`.
* `totalSpent_le_budget`: `Σ spent_i ≤ B` on every reachable book.
* `other_silo_step_preserves_slice`: no step at silo `j ≠ i` changes silo `i`'s slice, so an
  honest silo's remaining allowance cannot be consumed by the others.
* Tooth `unchecked_reclaim_overdraws`: a reclaim that settles `paid` without `paid ≤ cap` lets
  one Byzantine silo push committed spend past `B` on an explicit trace.

Every proof uses only `propext` and `Quot.sound`.
-/

public section
namespace Qsag.Cred.BoundedCounterSplit

set_option autoImplicit false

theorem ite_pos' {α : Sort _} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

theorem ite_neg' {α : Sort _} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by simp [h]

/-! ## Slices -/

/-- One silo's slice of the parent escrow. -/
inductive Slice where
  | unallocated
  /-- A bounded counter with cap `cap` and local spend `spent`. -/
  | live (cap spent : Nat)
  /-- Reclaimed: `paid` was settled and `cap - paid` returned to the parent. -/
  | closed (cap paid : Nat)
  deriving DecidableEq, Repr

namespace Slice

/-- Parent budget the slice holds: its cap while live, its settled spend once closed. -/
def committed : Slice → Nat
  | unallocated => 0
  | live cap _ => cap
  | closed _ paid => paid

/-- Spend recorded against the slice. -/
def spent : Slice → Nat
  | unallocated => 0
  | live _ s => s
  | closed _ paid => paid

/-- The most the parent can ever pay against the slice when its silo claims `claim`. -/
def payout : Slice → Nat → Nat
  | unallocated, _ => 0
  | live cap _, claim => min claim cap
  | closed _ paid, _ => paid

/-- Within cap. -/
def WF : Slice → Prop
  | unallocated => True
  | live cap s => s ≤ cap
  | closed cap paid => paid ≤ cap

/-- Local spend of `δ`: refused unless it stays within the cap. -/
def spendLocal : Slice → Nat → Option Slice
  | live cap s, δ => if s + δ ≤ cap then some (live cap (s + δ)) else none
  | _, _ => none

theorem spent_le_committed (s : Slice) (h : s.WF) : s.spent ≤ s.committed := by
  cases s with
  | unallocated => exact Nat.le_refl _
  | live cap sp => exact h
  | closed cap paid => exact Nat.le_refl _

theorem payout_le_committed (s : Slice) (claim : Nat) : s.payout claim ≤ s.committed := by
  cases s with
  | unallocated => exact Nat.le_refl _
  | live cap sp => exact Nat.min_le_right _ _
  | closed cap paid => exact Nat.le_refl _

theorem spendLocal_committed {s v : Slice} {δ : Nat} (h : s.spendLocal δ = some v) :
    v.committed = s.committed ∧ v.WF := by
  cases s with
  | live cap sp =>
    simp only [spendLocal] at h
    by_cases hc : sp + δ ≤ cap
    · rw [ite_pos' hc, Option.some.injEq] at h
      subst h
      exact ⟨rfl, hc⟩
    · rw [ite_neg' hc] at h
      cases h
  | unallocated => cases h
  | closed cap paid => cases h

end Slice

/-! ## Sums over silos -/

/-- `Σ_{j < n} g j`. -/
def rangeSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => rangeSum n g + g n

theorem rangeSum_congr {g h : Nat → Nat} :
    ∀ n, (∀ j, j < n → g j = h j) → rangeSum n g = rangeSum n h
  | 0, _ => rfl
  | n + 1, H => by
    simp only [rangeSum]
    rw [rangeSum_congr n (fun j hj => H j (by omega)), H n (by omega)]

theorem rangeSum_mono {g h : Nat → Nat} :
    ∀ n, (∀ j, j < n → g j ≤ h j) → rangeSum n g ≤ rangeSum n h
  | 0, _ => Nat.le_refl _
  | n + 1, H => by
    simp only [rangeSum]
    exact Nat.add_le_add (rangeSum_mono n (fun j hj => H j (by omega))) (H n (by omega))

/-- Point update of the slice map. -/
def upd (f : Nat → Slice) (i : Nat) (v : Slice) : Nat → Slice :=
  fun j => if j = i then v else f j

theorem upd_self (f : Nat → Slice) (i : Nat) (v : Slice) : upd f i v i = v := by
  simp [upd]

theorem upd_other (f : Nat → Slice) {i j : Nat} (v : Slice) (h : j ≠ i) : upd f i v j = f j := by
  simp [upd, h]

theorem upd_comm (f : Nat → Slice) {i j : Nat} (v u : Slice) (h : i ≠ j) :
    upd (upd f i v) j u = upd (upd f j u) i v := by
  funext x
  by_cases hx : x = i
  · subst hx
    simp [upd, h]
  · by_cases hy : x = j
    · subst hy
      simp [upd, hx]
    · simp [upd, hx, hy]

/-- Updating slice `i < n` changes the committed sum by the difference. -/
theorem rangeSum_upd (f : Nat → Slice) (i : Nat) (v : Slice) :
    ∀ n, i < n →
      rangeSum n (fun j => (upd f i v j).committed) + (f i).committed =
        rangeSum n (fun j => (f j).committed) + v.committed
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [rangeSum]
    by_cases hi : i = n
    · subst hi
      have hc : rangeSum i (fun j => (upd f i v j).committed) =
          rangeSum i (fun j => (f j).committed) :=
        rangeSum_congr i (fun j hj => by rw [upd_other f v (Nat.ne_of_lt hj)])
      rw [hc, upd_self]
      omega
    · have ih := rangeSum_upd f i v n (by omega)
      rw [upd_other f v (Ne.symm hi)]
      omega

/-! ## The book -/

/-- The parent side of a partitioned escrow over silos `0 ..< silos`. -/
structure Book where
  silos : Nat
  budget : Nat
  /-- Unallocated parent budget. -/
  remaining : Nat
  slice : Nat → Slice

namespace Book

def committed (b : Book) : Nat := rangeSum b.silos fun j => (b.slice j).committed
def totalSpent (b : Book) : Nat := rangeSum b.silos fun j => (b.slice j).spent

/-- Conservation and per-slice caps. -/
def Inv (b : Book) : Prop :=
  b.remaining + b.committed = b.budget ∧ ∀ j, j < b.silos → (b.slice j).WF

def init (k B : Nat) : Book := ⟨k, B, B, fun _ => .unallocated⟩

/-- Carve a fresh slice of `cap` for silo `i` out of the unallocated remainder. -/
def split (b : Book) (i cap : Nat) : Option Book :=
  if i < b.silos ∧ b.slice i = .unallocated ∧ cap ≤ b.remaining then
    some { b with remaining := b.remaining - cap, slice := upd b.slice i (.live cap 0) }
  else none

/-- Split several slices in order, all or nothing. -/
def splitMany (b : Book) : List (Nat × Nat) → Option Book
  | [] => some b
  | (i, c) :: rest => (b.split i c).bind fun b' => b'.splitMany rest

/-- A local spend at silo `i`; it reads and writes slice `i` only. -/
def spend (b : Book) (i δ : Nat) : Option Book :=
  if i < b.silos then ((b.slice i).spendLocal δ).map fun v => { b with slice := upd b.slice i v }
  else none

/-- Close silo `i`'s live slice, settling `paid ≤ cap` and returning `cap - paid`. -/
def reclaim (b : Book) (i paid : Nat) : Option Book :=
  match b.slice i with
  | .live cap _ =>
    if i < b.silos ∧ paid ≤ cap then
      some { b with remaining := b.remaining + (cap - paid), slice := upd b.slice i (.closed cap paid) }
    else none
  | _ => none

theorem init_inv (k B : Nat) : (init k B).Inv := by
  refine ⟨?_, fun _ _ => trivial⟩
  have : (init k B).committed = 0 := by
    unfold committed init
    have h : ∀ n, rangeSum n (fun _ => Slice.unallocated.committed) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp only [rangeSum, ih]; rfl
    exact h k
  rw [this]
  rfl

theorem split_inv {b b' : Book} {i cap : Nat} (hb : b.Inv) (h : b.split i cap = some b') :
    b'.Inv := by
  unfold split at h
  by_cases hc : i < b.silos ∧ b.slice i = .unallocated ∧ cap ≤ b.remaining
  · rw [ite_pos' hc, Option.some.injEq] at h
    subst h
    obtain ⟨hi, hu, hr⟩ := hc
    have hs := rangeSum_upd b.slice i (.live cap 0) b.silos hi
    rw [hu] at hs
    have e1 : Slice.unallocated.committed = 0 := rfl
    have e2 : (Slice.live cap 0).committed = cap := rfl
    rw [e1, e2] at hs
    refine ⟨?_, fun j hj => ?_⟩
    · show b.remaining - cap + rangeSum b.silos (fun j => (upd b.slice i (.live cap 0) j).committed) =
        b.budget
      have := hb.1
      unfold committed at this
      omega
    · show (upd b.slice i (.live cap 0) j).WF
      by_cases hji : j = i
      · rw [hji, upd_self]
        exact Nat.zero_le _
      · rw [upd_other _ _ hji]
        exact hb.2 j hj
  · rw [ite_neg' hc] at h
    cases h

theorem splitMany_inv : ∀ (l : List (Nat × Nat)) {b b' : Book}, b.Inv → b.splitMany l = some b' →
    b'.Inv
  | [], _, _, hb, h => by
    simp only [splitMany, Option.some.injEq] at h
    exact h ▸ hb
  | (i, c) :: rest, b, b', hb, h => by
    simp only [splitMany] at h
    cases hs : b.split i c with
    | none => rw [hs] at h; cases h
    | some b1 =>
      rw [hs] at h
      exact splitMany_inv rest (split_inv hb hs) h

theorem spend_inv {b b' : Book} {i δ : Nat} (hb : b.Inv) (h : b.spend i δ = some b') : b'.Inv := by
  unfold spend at h
  by_cases hi : i < b.silos
  · rw [ite_pos' hi] at h
    cases hv : (b.slice i).spendLocal δ with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hcv, hwf⟩ := Slice.spendLocal_committed hv
      have hs := rangeSum_upd b.slice i v b.silos hi
      refine ⟨?_, fun j hj => ?_⟩
      · show b.remaining + rangeSum b.silos (fun j => (upd b.slice i v j).committed) = b.budget
        have := hb.1
        unfold committed at this
        omega
      · show (upd b.slice i v j).WF
        by_cases hji : j = i
        · rw [hji, upd_self]
          exact hwf
        · rw [upd_other _ _ hji]
          exact hb.2 j hj
  · rw [ite_neg' hi] at h
    cases h

theorem reclaim_inv {b b' : Book} {i paid : Nat} (hb : b.Inv) (h : b.reclaim i paid = some b') :
    b'.Inv := by
  unfold reclaim at h
  cases hsi : b.slice i with
  | live cap sp =>
    rw [hsi] at h
    simp only at h
    by_cases hc : i < b.silos ∧ paid ≤ cap
    · rw [ite_pos' hc, Option.some.injEq] at h
      subst h
      have hs := rangeSum_upd b.slice i (.closed cap paid) b.silos hc.1
      rw [hsi] at hs
      have e1 : (Slice.live cap sp).committed = cap := rfl
      have e2 : (Slice.closed cap paid).committed = paid := rfl
      rw [e1, e2] at hs
      refine ⟨?_, fun j hj => ?_⟩
      · show b.remaining + (cap - paid) +
            rangeSum b.silos (fun j => (upd b.slice i (.closed cap paid) j).committed) = b.budget
        have := hb.1
        unfold committed at this
        have := hc.2
        omega
      · show (upd b.slice i (.closed cap paid) j).WF
        by_cases hji : j = i
        · rw [hji, upd_self]
          exact hc.2
        · rw [upd_other _ _ hji]
          exact hb.2 j hj
    · rw [ite_neg' hc] at h
      cases h
  | unallocated => rw [hsi] at h; cases h
  | closed cap paid' => rw [hsi] at h; cases h

/-! ## Traces -/

/-- One step at silo `j` with arbitrary (possibly adversarial) arguments. -/
inductive StepAt : Nat → Book → Book → Prop
  | split {b b' : Book} {i cap : Nat} : b.split i cap = some b' → StepAt i b b'
  | spend {b b' : Book} {i δ : Nat} : b.spend i δ = some b' → StepAt i b b'
  | reclaim {b b' : Book} {i paid : Nat} : b.reclaim i paid = some b' → StepAt i b b'

/-- Books reachable from `init k B`. -/
inductive Reachable (k B : Nat) : Book → Prop
  | init : Reachable k B (init k B)
  | step {b b' : Book} {i : Nat} : Reachable k B b → StepAt i b b' → Reachable k B b'

theorem stepAt_inv {i : Nat} {b b' : Book} (hb : b.Inv) : StepAt i b b' → b'.Inv
  | .split h => split_inv hb h
  | .spend h => spend_inv hb h
  | .reclaim h => reclaim_inv hb h

theorem stepAt_budget {i : Nat} {b b' : Book} : StepAt i b b' → b'.budget = b.budget ∧ b'.silos = b.silos
  | .split h => by
    unfold split at h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨rfl, rfl⟩
    · cases h
  | .spend h => by
    unfold spend at h
    split at h
    · cases hv : (b.slice _).spendLocal _ with
      | none => rw [hv] at h; cases h
      | some v => rw [hv, Option.map_some, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
    · cases h
  | .reclaim h => by
    unfold reclaim at h
    split at h
    · split at h
      · obtain rfl := Option.some.inj h; exact ⟨rfl, rfl⟩
      · cases h
    · cases h

/-- **Every reachable book conserves its budget and keeps every slice within its cap.** -/
theorem reachable_inv {k B : Nat} {b : Book} (h : Reachable k B b) : b.Inv ∧ b.budget = B ∧ b.silos = k := by
  induction h with
  | init => exact ⟨init_inv k B, rfl, rfl⟩
  | step _ hs ih =>
    obtain ⟨hB, hk⟩ := stepAt_budget hs
    exact ⟨stepAt_inv ih.1 hs, hB.trans ih.2.1, hk.trans ih.2.2⟩

/-! ## Byzantine silos cannot overspend -/

theorem payouts_le_budget (b : Book) (hb : b.Inv) (claims : Nat → Nat) :
    rangeSum b.silos (fun j => (b.slice j).payout (claims j)) ≤ b.budget := by
  have := rangeSum_mono (g := fun j => (b.slice j).payout (claims j))
    (h := fun j => (b.slice j).committed) b.silos (fun j _ => Slice.payout_le_committed _ _)
  have h1 := hb.1
  unfold committed at h1
  omega

/-- **Whatever every silo claims, total settlement is at most the escrow budget.** -/
theorem byzantine_payout_le_budget {k B : Nat} {b : Book} (h : Reachable k B b) (claims : Nat → Nat) :
    rangeSum k (fun j => (b.slice j).payout (claims j)) ≤ B := by
  obtain ⟨hb, hB, hk⟩ := reachable_inv h
  rw [← hB, ← hk]
  exact payouts_le_budget b hb claims

/-- **`Σ spent_i ≤ B` on every reachable book.** -/
theorem totalSpent_le_budget {k B : Nat} {b : Book} (h : Reachable k B b) : b.totalSpent ≤ B := by
  obtain ⟨hb, hB, -⟩ := reachable_inv h
  have := rangeSum_mono (g := fun j => (b.slice j).spent) (h := fun j => (b.slice j).committed)
    b.silos (fun j hj => Slice.spent_le_committed _ (hb.2 j hj))
  have h1 := hb.1
  unfold committed at h1
  unfold totalSpent
  omega

/-! ## Spends are local -/

/-- **A spend touches neither the parent remainder nor any other slice.** -/
theorem spend_frame {b b' : Book} {i δ : Nat} (h : b.spend i δ = some b') :
    b'.remaining = b.remaining ∧ b'.budget = b.budget ∧ ∀ j, j ≠ i → b'.slice j = b.slice j := by
  unfold spend at h
  by_cases hi : i < b.silos
  · rw [ite_pos' hi] at h
    cases hv : (b.slice i).spendLocal δ with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, fun j hj => upd_other _ _ hj⟩
  · rw [ite_neg' hi] at h
    cases h

/-- **Whether a spend succeeds is decided by the silo's own slice alone.** -/
theorem spend_decided_locally (b : Book) (i δ : Nat) (hi : i < b.silos) :
    (b.spend i δ).isSome = ((b.slice i).spendLocal δ).isSome := by
  unfold spend
  rw [ite_pos' hi, Option.isSome_map]

/-- **Spends at different silos commute.** -/
theorem spend_comm (b : Book) {i j : Nat} (a c : Nat) (hij : i ≠ j) :
    (b.spend i a).bind (fun b1 => b1.spend j c) = (b.spend j c).bind (fun b1 => b1.spend i a) := by
  unfold spend
  by_cases hi : i < b.silos <;> by_cases hj : j < b.silos <;>
    cases hvi : (b.slice i).spendLocal a <;> cases hvj : (b.slice j).spendLocal c <;>
    simp [hi, hj, hvi, hvj, upd_other _ _ hij, upd_other _ _ (Ne.symm hij), upd_comm _ _ _ hij]

/-- **Reclaim returns exactly the unspent part of the slice to the parent.** -/
theorem reclaim_returns_exact {b b' : Book} {i paid cap sp : Nat} (hs : b.slice i = .live cap sp)
    (h : b.reclaim i paid = some b') :
    b'.remaining = b.remaining + (cap - paid) ∧ b'.slice i = .closed cap paid ∧ paid ≤ cap := by
  unfold reclaim at h
  rw [hs] at h
  simp only at h
  by_cases hc : i < b.silos ∧ paid ≤ cap
  · rw [ite_pos' hc, Option.some.injEq] at h
    subst h
    exact ⟨rfl, upd_self _ _ _, hc.2⟩
  · rw [ite_neg' hc] at h
    cases h

/-- **No step at another silo changes an honest silo's slice.** -/
theorem other_silo_step_preserves_slice {i j : Nat} {b b' : Book} (hji : j ≠ i)
    (h : StepAt j b b') : b'.slice i = b.slice i := by
  cases h with
  | split h =>
    unfold split at h
    split at h
    · obtain rfl := Option.some.inj h; exact upd_other _ _ (Ne.symm hji)
    · cases h
  | spend h => exact (spend_frame h).2.2 i (Ne.symm hji)
  | reclaim h =>
    unfold reclaim at h
    split at h
    · split at h
      · obtain rfl := Option.some.inj h; exact upd_other _ _ (Ne.symm hji)
      · cases h
    · cases h

/-! ## Tooth: settlement without the cap check -/

/-- Reclaim that settles whatever the silo claims. -/
def reclaimUnchecked (b : Book) (i paid : Nat) : Option Book :=
  match b.slice i with
  | .live cap _ =>
    some { b with remaining := b.remaining + (cap - paid), slice := upd b.slice i (.closed cap paid) }
  | _ => none

/-- **One Byzantine silo overdraws a budget of 10 by settling 11 against a cap of 10.** -/
theorem unchecked_reclaim_overdraws :
    ∃ b b' : Book, (init 1 10).split 0 10 = some b ∧ reclaimUnchecked b 0 11 = some b' ∧
      b'.totalSpent > 10 := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  decide

/-- The checked reclaim refuses the same settlement. -/
theorem checked_reclaim_refuses :
    ∃ b : Book, (init 1 10).split 0 10 = some b ∧ b.reclaim 0 11 = none :=
  ⟨_, rfl, rfl⟩

end Book

end Qsag.Cred.BoundedCounterSplit
end

#verify_constructive Qsag.Cred.BoundedCounterSplit.Book.reachable_inv
  Qsag.Cred.BoundedCounterSplit.Book.byzantine_payout_le_budget
  Qsag.Cred.BoundedCounterSplit.Book.totalSpent_le_budget
  Qsag.Cred.BoundedCounterSplit.Book.spend_comm
  Qsag.Cred.BoundedCounterSplit.Book.spend_frame
  Qsag.Cred.BoundedCounterSplit.Book.spend_decided_locally
  Qsag.Cred.BoundedCounterSplit.Book.reclaim_returns_exact
  Qsag.Cred.BoundedCounterSplit.Book.other_silo_step_preserves_slice
  Qsag.Cred.BoundedCounterSplit.Book.splitMany_inv
  Qsag.Cred.BoundedCounterSplit.Book.unchecked_reclaim_overdraws
  Qsag.Cred.BoundedCounterSplit.Book.checked_reclaim_refuses
