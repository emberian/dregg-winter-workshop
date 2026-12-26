-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AutopoieticVenue
import PanZk.Zkvm.BlindCombinatorialClearing
import PanZk.Zkvm.SplitRangeProverMarket

/-! Funding a ladder, checking allocations and assigning ready jobs. -/

namespace PanZk.Zkvm.DarkLadderVenue

/-- Sort the deposited lots, retaining each supplier and every repeated price. -/
def priceBook (deposits : List Lot) : List Lot :=
  deposits.mergeSort fun a b => decide (a.price ≤ b.price)

theorem priceBook_ordered (xs : List Lot) :
    Ordered (priceBook xs) ∧ (priceBook xs).Perm xs := by
  refine ⟨?_, List.mergeSort_perm ..⟩
  exact (List.pairwise_mergeSort (fun a b c h₁ h₂ => by simp at h₁ h₂ ⊢; omega)
    (fun a b => by simp; omega) _).imp fun h => by simpa using h

/-- Start with every lot on deposit. A trade to any legal cursor followed
by any interleaving of trades and exits preserves both reserve identities. -/
def deposited (book : List Lot) : Vault := ⟨book, 0, book.length, 0⟩

theorem deposited_run (deposits : List Lot) {k : Nat} (bound : k ≤ deposits.length)
    {w : Vault} (r : Run (move (deposited (priceBook deposits)) k) w) :
    Backed w := by
  obtain ⟨sorted, perm⟩ := priceBook_ordered deposits
  have start : Backed (deposited (priceBook deposits)) := ⟨sorted, Nat.zero_le _, rfl, rfl⟩
  have fits : k ≤ (priceBook deposits).length := by rw [perm.length_eq]; exact bound
  exact funded_run (funded_step start (.trade k fits)) r

/-- The zip alone loses a trailing order or allocation. Check both lengths first. -/
def allocationsFit (orders : List IncidenceOrder) (alloc : List Nat) : Bool :=
  orders.length == alloc.length &&
    (orders.zip alloc).all fun p => p.2 ≤ p.1.totalLots

theorem allocationsFit_iff (orders : List IncidenceOrder) (alloc : List Nat) :
    allocationsFit orders alloc = true ↔ incidenceFeasibleAllocs orders alloc := by
  induction orders generalizing alloc with
  | nil => cases alloc <;> simp [allocationsFit, incidenceFeasibleAllocs]
  | cons o os ih =>
    cases alloc with
    | nil => simp [allocationsFit, incidenceFeasibleAllocs]
    | cons z zs =>
      simp only [incidenceFeasibleAllocs, ← ih]
      simp [allocationsFit, and_left_comm]

#tooth trailing_allocation_refused : ∀ (orders : List IncidenceOrder) (z : Nat),
    allocationsFit orders (orders.map IncidenceOrder.totalLots ++ [z]) = false := by
  intro orders z
  simp [allocationsFit]

end PanZk.Zkvm.DarkLadderVenue

namespace PanZk.Zkvm.AutopoieticVenue
/-- Both destination balances are determined, even with excess deposits.
The reverse direction uses the reserve transition established for the book. -/
theorem Ladder.swap_exact {a b : Ladder} (book : b.book = a.book) (depth : b.depth = a.depth)
    (src : a.part ≤ a.depth * (a.book.length - a.k))
    (dst : b.part ≤ b.depth * (b.book.length - b.k)) (x y base quote : Nat) :
    a.swap b (a.unsold + x) (a.quote + y) base quote ↔
      base = b.unsold + x ∧ quote = b.quote + y := by
  have move := Ladder.move book depth src dst x y
  constructor
  · intro swapped
    have srcBase := swapped.2.2.1
    have srcQuote := swapped.2.2.2
    have dstBase := move.2.2.1
    have dstQuote := move.2.2.2
    constructor <;> omega
  · rintro ⟨rfl, rfl⟩
    exact move

#tooth cannot_keep_one_quote : ∀ (a b : Ladder) (base base' extra : Nat),
    ¬ a.swap b base (a.quote + extra + 1) base' (b.quote + extra) := by
  intro a b base base' extra
  intro h
  have := h.2.2.2
  omega

end PanZk.Zkvm.AutopoieticVenue

namespace PanZk.Zkvm.BlindCombinatorialClearing

/-- Exact boundary of the modeled enclave condition. This does not infer
physical integrity from an attestation. The breached view returns the secret. -/
theorem enclave_unbroken_iff {e : EnclaveState} {a b : Nat} (apart : a ≠ b) :
    SolverEnclaveUnbroken e ↔ privateMemoryView e a = privateMemoryView e b := by
  cases e <;> simp [SolverEnclaveUnbroken, privateMemoryView, apart]

#tooth breached_view_distinguishes : ∀ {a b : Nat}, a ≠ b →
    privateMemoryView .breached a ≠ privateMemoryView .breached b := by
  intro a b apart
  exact fun eq => apart (Option.some.inj eq)

end PanZk.Zkvm.BlindCombinatorialClearing

namespace PanZk.Zkvm.SplitRangeProverMarket
variable {K : Type}

/-- Supply verified submissions for the jobs ready at the start of a
round. Recompute readiness after running each round, including other traffic. -/
def assignedRound (jobs : List Job) (s : Made K) (owner : Job → K) : Round K :=
  (jobs.filter (takes s)).map fun j => Event.submit (owner j) j true

theorem assigned_live (jobs : List Job) (s : Made K) (owner : Job → K) (before after : Round K) :
    Live jobs s (before ++ assignedRound jobs s owner ++ after) := by
  intro j hj take
  exact ⟨owner j, List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨hj, take⟩, rfl⟩))⟩

def schedule (jobs : List Job) (owner : Job → K) : Nat → Made K → List (Round K)
  | 0, _ => []
  | n+1, s =>
    let r := assignedRound jobs s owner
    r :: schedule jobs owner n (run s r)

theorem schedule_live (jobs : List Job) (owner : Job → K) (n : Nat) (s : Made K) :
    LiveRun jobs s (schedule jobs owner n s) ∧ (schedule jobs owner n s).length = n := by
  induction n generalizing s with
  | zero => exact ⟨trivial, rfl⟩
  | succ n ih =>
    have h := ih (run s (assignedRound jobs s owner))
    have live : Live jobs s (assignedRound jobs s owner) := by
      simpa using assigned_live jobs s owner [] []
    exact ⟨⟨live, h.1⟩, congrArg Nat.succ h.2⟩

theorem assigned_decision (owner : Job → K) {a b j : Nat} (h : a < b) (w : b - a ≤ 2 ^ j)
    (s : Made K) :
    ∃ k, who (runs s (schedule (spanJobs a b) owner (j + 3) s)) (.decide a b) = some k := by
  obtain ⟨live, len⟩ := schedule_live (spanJobs a b) owner (j + 3) s
  exact dyadic_tree_race_liveness h w s _ live (Nat.le_of_eq len.symm)

#tooth claimed_leaf_is_not_a_proof : ∀ (k : K) (a : Nat),
    ¬ Live [.leaf a] [] [.claim k (.leaf a)] := by
  intro k a
  intro live
  obtain ⟨_, h⟩ := live (.leaf a) List.mem_cons_self rfl
  simp at h

end PanZk.Zkvm.SplitRangeProverMarket

open PanZk.Zkvm.DarkLadderVenue PanZk.Zkvm.AutopoieticVenue
open PanZk.Zkvm.BlindCombinatorialClearing PanZk.Zkvm.SplitRangeProverMarket
#assert_std_axioms priceBook_ordered deposited_run allocationsFit_iff trailing_allocation_refused
  Ladder.swap_exact cannot_keep_one_quote enclave_unbroken_iff breached_view_distinguishes
  assigned_live schedule_live assigned_decision claimed_leaf_is_not_a_proof
