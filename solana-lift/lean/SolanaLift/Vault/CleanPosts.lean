-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanLife
import SolanaLift.Vault.CleanTag

/-!
# Final account writes of the custody handlers

Each of enqueue, settle, close and reclaim ends with a block of stores to
the second account. The prefix fixes the account pointer. The suffix writes
pairwise disjoint words from heap or literals. These words are therefore
readable in the exact returned memory, even when accounts are repeated.
-/
namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

namespace Tail

abbrev Assignment := Nat × E

def stores (xs : List Assignment) := xs.map fun (o, v) => Stm.st .b8 (acct 1) o v

abbrev apart (o p : Nat) : Prop := o + 8 ≤ p ∨ p + 8 ≤ o

abbrev fits (xs : List Assignment) : Prop :=
  (∀ x ∈ xs, x.1 < 32768) ∧ xs.Pairwise (fun x y => apart x.1 y.1)

def Target (g : GuestMem) (a : Nat) : Prop :=
  Flat g ∧ wd g (table + 8) = some (.ofNat a) ∧ input ≤ a ∧ a < 2 ^ 40

def Saves (g m : GuestMem) (a : Nat) (xs : List Assignment) : Prop :=
  (∀ p, p + 8 ≤ input → wd m p = wd g p) ∧
  (∀ o, o < 32768 → (∀ z ∈ xs, apart o z.1) → wd m (a + o) = wd g (a + o))

section
variable {g m : GuestMem} {a o : Nat} {S : Runtime} {v : E} {n d : Nat}

theorem one (R : Target g a) (ho : o < 32768)
    (run : (Stm.st .b8 (acct 1) o v).eval S statements (n + 1) d g = .ok m) :
    Target m a ∧ Saves g m a [(o, v)] ∧ ∃ x, v.val g = some x ∧ wd m (a + o) = some x := by
  obtain ⟨F, t, low, high⟩ := R
  have r := Res.of_ok run
  have p : (acct 1).val g = some (.ofNat a) := (at_val ..).trans t
  rw [p, Option.bind_some] at r
  obtain ⟨x, hx, st⟩ := Option.bind_eq_some_iff.mp r
  rw [off_nat ho, ofNat_add] at st
  have K := store_keeps F st
  rw [lit_toNat (by omega)] at K
  have kept : ∀ p, p + 8 ≤ input → wd m p = wd g p := by
    intro p hp
    exact K.wd F (by unfold input at hp; omega) (by
      intro z hz
      cases List.mem_singleton.mp hz
      exact Or.inl (Nat.le_trans hp (by change input ≤ a + o; omega)))
  refine ⟨⟨K.flat, (kept _ (by decide)).trans t, low, high⟩, ⟨kept, ?_⟩,
    x, hx, store_load F st⟩
  intro q hq away
  have e : apart q o := away _ List.mem_cons_self
  apply K.wd F (by omega)
  intro z hz
  cases List.mem_singleton.mp hz
  change a + q + 8 ≤ a + o ∨ a + o + 8 ≤ a + q
  unfold apart at e
  omega

def result (m : GuestMem) (a : Nat) (xs : List Assignment) : Prop :=
  ∀ z ∈ xs, ∃ u x, (∀ p, p + 8 ≤ input → wd m p = wd u p) ∧
    z.2.val u = some x ∧ wd m (a + z.1) = some x

/-- No remaining write changes an earlier word. The value is the one
read at its own write, and the heap is unchanged through the suffix. -/
theorem written {xs : List Assignment} (R : Target g a) (bound : fits xs)
    (r : Runs S statements (stores xs) g m) : Saves g m a xs ∧ result m a xs := by
  induction xs generalizing g with
  | nil => cases r; exact ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ h => by cases h⟩
  | cons z xs ih =>
    obtain ⟨o, v⟩ := z
    obtain ⟨small, sep⟩ := bound
    obtain ⟨off, rest⟩ := List.pairwise_cons.mp sep
    have ho : o < 32768 := small _ List.mem_cons_self
    obtain ⟨_, _, u, run, rr⟩ := r.cons
    obtain ⟨R', K, x, hx, put⟩ := one R ho run
    obtain ⟨L, tail⟩ := ih R' ⟨fun z h => small z (List.mem_cons_of_mem _ h), rest⟩ rr
    have heap_ : ∀ p, p + 8 ≤ input → wd m p = wd g p :=
      fun p hp => (L.1 p hp).trans (K.1 p hp)
    refine ⟨⟨heap_, fun p hp away => ?_⟩, fun z hz => ?_⟩
    · exact (L.2 p hp fun z hz => away z (List.mem_cons_of_mem _ hz)).trans
        (K.2 p hp fun z hz => by cases List.mem_singleton.mp hz; exact away _ List.mem_cons_self)
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨g, x, heap_, hx, (L.2 o ho off).trans put⟩
    · exact tail z hz

theorem cut : ∀ (xs ys : List Stm) {g m : GuestMem},
    (Stm.all (xs ++ ys)).eval S statements (n + 1) d g = .ok m →
    ∃ u, (Stm.all xs).eval S statements (n + 1) d g = .ok u ∧
      (Stm.all ys).eval S statements (n + 1) d u = .ok m := by
  intro xs
  induction xs with
  | nil => intro ys g m h; exact ⟨g, rfl, h⟩
  | cons x xs ih =>
    intro ys g m h
    cases ys with
    | nil => rw [List.append_nil] at h; exact ⟨m, h, rfl⟩
    | cons y ys =>
      obtain ⟨p, hx, hr⟩ := all_cut (a := x) (l := xs ++ y :: ys) (by simp) h
      cases xs with
      | nil => exact ⟨_, hx, hr⟩
      | cons z zs =>
        obtain ⟨u, hu, hm⟩ := ih _ hr
        refine ⟨u, ?_, hm⟩
        show (x.eval S statements (n + 1) d g).bind _ = _
        rw [hx]
        exact hu

def leading (s : Stm) (xs : List Assignment) := s.list.take (s.list.length - xs.length)

theorem final_writes {s : Stm} {g₀ : GuestMem} {c D l j : Nat} {A L : Nat → Nat}
    (T : Frames S) (B : Began g₀ g c A L D l) (few : 2 ≤ j) (enough : j ≤ c) (small : j ≤ 5)
    (r : s.eval S statements (n + 1) d g = .ok m)
    (xs : List Assignment) (text : s = Stm.all (leading s xs ++ stores xs))
    (safe : Tag.checked (Stm.all (leading s xs)) (Tag.pointers j) = true)
    (list : (Stm.all (stores xs)).list = stores xs) (bound : fits xs) :
    result m (A 1) xs := by
  obtain ⟨u, before, after⟩ := cut (S := S) (n := n) (d := d) (g := g) (m := m)
    (leading s xs) (stores xs) (by rw [← text]; exact r)
  obtain ⟨F, H⟩ := Tag.checked_ok T (Tag.start B enough small) safe before
  have inRange : 1 < c := by omega
  have low := B.walked.walk.low 1 inRange
  have upper := B.walked.walk.top 1 inRange
  have := B.walked.high
  have R : Target u (A 1) := ⟨F,
    (H (table + 8) (by decide) (by decide)).trans (B.walked.walk.table 1 inRange), by omega, by omega⟩
  have tail := Runs.list (Runs.one after)
  rw [list] at tail
  exact (written R bound tail).2

theorem result.zero {xs : List Assignment} (h : result m a xs) (p : (o, 0) ∈ xs) :
    wd m (a + o) = some 0 := by
  obtain ⟨u, x, _, hx, done_⟩ := h _ p
  cases hx
  exact done_

theorem result.next {xs : List Assignment} (h : result m a xs) (p : (o, at_ cSeq + 1) ∈ xs) :
    ∃ seq, wd m cSeq = some seq ∧ wd m (a + o) = some (seq + 1) := by
  obtain ⟨u, x, heap_, hx, done_⟩ := h _ p
  obtain ⟨seq, b, hseq, hb, rfl⟩ := E.bin_some hx
  cases hb
  exact ⟨seq, (heap_ cSeq (by decide)).trans ((at_val ..).symm.trans hseq), done_⟩

theorem result.saved {xs : List Assignment} {p : Nat} (h : result m a xs)
    (hp : p + 8 ≤ input) (mem : (o, at_ p) ∈ xs) :
    wd m (a + o) = wd m p := by
  obtain ⟨u, x, heap_, hx, done_⟩ := h _ mem
  exact done_.trans ((heap_ p hp).trans ((at_val ..).symm.trans hx)).symm
end

def closed : List Assignment := [(aLamports, 0), (aLen, 0), (aOwner, 0), (aOwner+8, 0),
  (aOwner+16, 0), (aOwner+24, 0)]

def entered : List Assignment := [(aData + v3InboxSeq, at_ cSeq + 1),
  (aData + v3InboxChain, w8 (lit cDigest2) 0), (aData + v3InboxChain + 8, w8 (lit cDigest2) 8),
  (aData + v3InboxChain + 16, w8 (lit cDigest2) 16), (aData + v3InboxChain + 24, w8 (lit cDigest2) 24)]

def settled : List Assignment := [(aData + v3ConsumedSeq, at_ cConsTo),
  (aData + v3LastL1RefSlot, at_ cRefSlot), (aData + v3LastSettleSlot, at_ cNow),
  (aData + v3BatchSeq, at_ cSeq + 1)]

end Tail

/-- The committed words in the handler's return buffer. These are account
addresses from the initial account walk, not pointers supplied as premises. -/
structure FinalWrites (m : GuestMem) (op a : Nat) : Prop where
  enqueue : op = opEnqueue → ∃ seq, wd m cSeq = some seq ∧
    wd m (a + (aData + v3InboxSeq)) = some (seq + 1)
  settle : op = opSettle → (∃ seq, wd m cSeq = some seq ∧
    wd m (a + (aData + v3BatchSeq)) = some (seq + 1)) ∧
    wd m (a + (aData + v3ConsumedSeq)) = wd m cConsTo ∧
    wd m (a + (aData + v3LastL1RefSlot)) = wd m cRefSlot ∧
    wd m (a + (aData + v3LastSettleSlot)) = wd m cNow
  closed : op = opCloseConsumedInbox ∨ op = opReclaimUnconsumedInbox →
    wd m (a + aLamports) = some 0 ∧ wd m (a + aLen) = some 0 ∧
    ∀ i, i < 4 → wd m (a + (aOwner + 8 * i)) = some 0

open Tail in
theorem Dispatched.final_writes {S : Runtime} {g₀ g m : GuestMem} {op c D l : Nat} {A L : Nat → Nat}
    (r : Dispatched S g m op) (B : Began g₀ g c A L D l) (T : Frames S) :
    FinalWrites m op (A 1) := by
  have count := r.count B
  constructor
  · rintro rfl
    cases r with
    | enqueue h =>
      have post := Tail.final_writes (j := 3) T B (by decide) count.1 (by decide) h
        entered (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      exact post.next (by decide)
  · rintro rfl
    cases r with
    | settle h =>
      have := count.2.2.1 rfl
      have post := Tail.final_writes (j := 4) T B (by decide) (by omega) (by decide) h
        settled (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      exact ⟨post.next (by decide), post.saved (by decide) (by decide),
        post.saved (by decide) (by decide), post.saved (by decide) (by decide)⟩
  · intro closing
    have post : result m (A 1) Tail.closed := by
      rcases closing with rfl | rfl
      · have four : c = 4 := List.mem_singleton.mp (r.counts B)
        cases r with
        | closeConsumedInbox h =>
          exact Tail.final_writes (j := 4) T B (by decide) (by omega)
            (by decide) h Tail.closed (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      · cases r with
        | reclaimUnconsumedInbox h =>
          exact Tail.final_writes (j := 3) T B (by decide) count.1
            (by decide) h Tail.closed (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    refine ⟨post.zero (by decide), post.zero (by decide), fun i hi => post.zero ?_⟩
    exact (by decide : ∀ i, i < 4 → (aOwner + 8 * i, (0 : E)) ∈ Tail.closed) i hi

#assert_std_axioms Dispatched.final_writes
end SolanaLift.Vault.Clean
