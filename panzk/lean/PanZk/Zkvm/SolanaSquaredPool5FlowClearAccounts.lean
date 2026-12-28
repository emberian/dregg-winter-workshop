-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearStep
import PanZk.Zkvm.SolanaSquaredBook.Follow
import PanZk.Zkvm.SolanaSquaredBook.Queries

/-! Two wind_out::account reads in a single step, with the precise
compression queries needed by the ledger's account opening theorem.
The root and inbox must be those immediately before this transaction. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

structure Accounts where
  notes : List Word
  pool : List Word

/-- The wire orders the deepest 32-sibling path first. Book.Page
stores the shallowest path first. Each path starts at its leaf. -/
def readPage (inbox : Word) (w : List Word) : Option Page :=
  let n := (w.getD 36 0).toNat
  if 1 ≤ n ∧ n ≤ 8 ∧ w.length = 37 + 128*n then
    some ⟨(List.range 6).map (fun i => dgAt w (12 + 4*i)),
      ((List.range n).map fun q => (List.range 32).map fun i => dgAt w (37 + 128*q + 4*i)).reverse,
      dgAt w 0, dgAt w 4, ⟨w.getD 9 0, inbox, 0, 0⟩, ⟨w.getD 8 0, w.getD 10 0, w.getD 11 0, 0⟩⟩
  else none

def pageOK (root address vk before : Dg) (nonce slot : Word) (p : Page) :=
  let row := p.record
  let tag := row.getD 2 Dg.zero
  decide (row.length = 6 ∧ row.headD Dg.zero = address ∧ row.getD 1 Dg.zero = vk ∧
    (tag.a = 5 ∨ tag.a = 6) ∧ tag.b = nonce ∧ row.getD 4 Dg.zero = before ∧ p.sums.b = slot ∧
    p.siblings ≠ [] ∧ (∀ s ∈ p.siblings, s.length = 32) ∧ p.root compress = root)

def holdings (asset : Word) (data : Dg) (port : Dg) :=
  let cash := data.a + data.c
  let stock := data.b + data.d
  decide (port = ⟨2, cash, asset, stock⟩ ∨ (stock = 0 ∧ port = ⟨1, cash, 0, 0⟩))

def accountsOK (root : Dg) (inbox : Word) (p : Prior) (data : Dg) (a : Accounts) : Bool :=
  match readPage inbox a.notes, readPage inbox a.pool with
  | some x, some y =>
    pageOK root p.account p.vk p.pre p.nonce p.slot x &&
      pageOK root p.venue p.poolVk p.poolBefore p.poolNonce p.slot y &&
      holdings p.asset data (y.record.getD 5 Dg.zero)
  | _, _ => false

private def branchInputs : List Dg → Nat → Dg → Queries
  | [], _, _ => []
  | s :: ss, i, x =>
    let ab := if i % 2 = 1 then (s,x) else (x,s)
    ab :: branchInputs ss (i/2) (compress ab.1 ab.2)

private def placeInputs (i : Nat) (v : Dg) : Nat → List (List Dg) → Queries
  | _, [] => []
  | q, [s] => branchInputs s (digit q (placeOf compress i)) v
  | q, s :: t :: l =>
    let next := climbs compress i v (q+1) (t :: l)
    (Dg.zero, next) :: (branchInputs s (digit q (placeOf compress i)) (compress Dg.zero next) ++
      placeInputs i v (q+1) (t :: l))

def pageInputs (p : Page) : Queries :=
  let low := [p.accounts compress, p.done, p.counts]
  (Dg.zero, dgOf p.place) :: (chainInputs compress Dg.zero p.record ++
    (placeInputs p.place (chain compress p.record) 0 p.siblings ++
      (chainInputs compress Dg.zero low ++ chainInputs compress Dg.zero [chain compress low, p.registry, p.sums])))

variable {Q : Book.Asked}

private theorem branch_asked : ∀ {ss : List Dg} {i : Nat} {x : Dg},
    Covers Q (branchInputs ss i x) → ClimbIn compress Q ss i x
  | [], _, _, _ => trivial
  | s :: ss, i, x, h => by
    by_cases bit : i % 2 = 1 <;>
      simp only [branchInputs, ClimbIn, bit, ↓reduceIte] at h ⊢ <;>
      exact ⟨h _ _ List.mem_cons_self, branch_asked (ss := ss) (i := i/2)
        fun a b hb => h a b (List.mem_cons_of_mem _ hb)⟩

private theorem places_asked {i : Nat} {v : Dg} : ∀ {ss : List (List Dg)} {q : Nat},
    ss ≠ [] → (∀ s ∈ ss, s.length = 32) → Covers Q (placeInputs i v q ss) →
    ClimbsIn compress Q i v q ss
  | [], _, ne, _, _ => absurd rfl ne
  | [s], _, _, size, h => ⟨size s List.mem_cons_self, branch_asked h⟩
  | s :: t :: l, q, _, size, h => by
    rw [placeInputs] at h
    have rest := Covers.split (Q := Q) (xs := branchInputs s (digit q (placeOf compress i))
      (compress Dg.zero (climbs compress i v (q+1) (t :: l)))) (ys := placeInputs i v (q+1) (t :: l))
      fun a b hb => h a b (List.mem_cons_of_mem _ hb)
    exact ⟨size s List.mem_cons_self, h _ _ List.mem_cons_self, branch_asked rest.1,
      places_asked (ss := t :: l) (q := q+1) (by simp)
        (fun x hx => size x (List.mem_cons_of_mem _ hx)) rest.2⟩

theorem page_opened {root address vk before : Dg} {nonce slot : Word} {p : Page}
    (ok : pageOK root address vk before nonce slot p = true) (qs : Covers Q (pageInputs p)) :
    Opens compress Q root (slotOf address) p.record := by
  obtain ⟨len, head, _, _, _, _, _, ne, size, eq⟩ := of_decide_eq_true ok
  have rest : Covers Q (pageInputs p).tail := fun a b hb => qs a b (List.mem_cons_of_mem _ hb)
  simp only [pageInputs, List.tail_cons] at rest
  have shown : p.Shows compress Q root :=
    ⟨by omega, ⟨rest.split.1.chain, places_asked ne size rest.split.2.split.1,
      rest.split.2.split.2.split.1.chain, rest.split.2.split.2.split.2.chain⟩, eq⟩
  rw [← head]
  exact shown.opens

theorem accounts_opened {root : Dg} {inbox : Word} {p : Prior} {data : Dg} {a : Accounts}
    (ok : accountsOK root inbox p data a = true) :
    ∃ x y, readPage inbox a.notes = some x ∧ readPage inbox a.pool = some y ∧
      pageOK root p.account p.vk p.pre p.nonce p.slot x = true ∧
      pageOK root p.venue p.poolVk p.poolBefore p.poolNonce p.slot y = true ∧
      holdings p.asset data (y.record.getD 5 Dg.zero) = true ∧
      let qs := pageInputs x ++ pageInputs y
      Opens compress (fun u v => (u,v) ∈ qs) root (slotOf p.account) x.record ∧
      Opens compress (fun u v => (u,v) ∈ qs) root (slotOf p.venue) y.record := by
  unfold accountsOK at ok
  split at ok
  · rename_i x y hx hy
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨left, right⟩, held⟩ := ok
    exact ⟨x, y, hx, hy, left, right, held,
      page_opened left (fun _ _ h => List.mem_append_left _ h),
      page_opened right (fun _ _ h => List.mem_append_right _ h)⟩
  · cases ok

#assert_std_axioms page_opened accounts_opened

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
