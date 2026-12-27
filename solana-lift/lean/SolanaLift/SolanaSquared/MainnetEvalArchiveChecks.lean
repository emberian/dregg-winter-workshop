-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalArchiveRecord
import SolanaLift.SolanaSquared.MainnetEvalArchiveOutbox

/-! # Checking an inbox witness against the pre-dispatch pages

The history is newest first. The index names the creation. Only the runs
before that index in the list can subsequently have closed the record.
The checks refer to the archive's logical page reader. -/

namespace SolanaLift.SolanaSquared.Whole.Archive
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean Clean.Inbox
open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false
noncomputable section

variable {I v k : Dg} {r : Past_} {xs : List Past_} {start : Nat}

def postedAt (v : Dg) (r : Past_) : Bool :=
  decide (opcode r = opEnqueue) && decide (key r 1 = v)

theorem posted_of_check (h : postedAt v r = true) : Posted v r := by
  simpa only [postedAt, Bool.and_eq_true, decide_eq_true_eq, Posted] using h

def excludes (k : Dg) (r : Past_) : Bool :=
  (roles (opcode r)).all fun j => decide (j < AccountScan.num (page r) countAt → key r j ≠ k)

theorem available_of_excludes (h : excludes k r = true) : Available k r := by
  intro j hj
  exact of_decide_eq_true (List.all_eq_true.mp h j hj)

/-- Test the actual returned account, including the presence of all four
owner words. A missing word cannot stand for a zero limb. -/
def liveAt (I : Dg) (x : Acc) : Bool :=
  let owner := fun j => (x.hw (aOwner + 8*j)).getD 0
  ((List.range 4).all fun j => decide (x.hw (aOwner + 8*j) = some (owner j))) &&
    decide (dg4 owner = I) && decide (200 ≤ x.len) &&
    decide (x.w 0 = some (word "SSQINBOX")) && decide (0 < balance x)

theorem live_of_check {x : Acc} (h : liveAt I x = true) : LiveRecord I x := by
  simp only [liveAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨words, owner⟩, size⟩, tag⟩, paid⟩ := h
  exact ⟨⟨_, words, owner⟩, size, tag, paid⟩

def selectedAt (I v k : Dg) : Nat → List Past_ → Bool
  | _, [] => false
  | 0, post :: _ => postedAt v post && decide (key post 2 = k) && liveAt I (created post)
  | n+1, t :: rest => excludes k t && selectedAt I v k n rest

theorem selected_of_index : ∀ {n : Nat} {ys : List Past_},
    selectedAt I v k n ys = true → Selected I v k ys
  | _, [], h => by simp [selectedAt] at h
  | 0, post :: rest, h => by
    obtain ⟨⟨a,b⟩,c⟩ := (show (postedAt v post = true ∧ key post 2 = k) ∧
      liveAt I (created post) = true by
      simpa only [selectedAt, Bool.and_eq_true, decide_eq_true_eq] using h)
    exact ⟨[], post, rest, rfl, posted_of_check a, b, live_of_check c, by simp⟩
  | n+1, t :: rest, h => by
    rw [selectedAt, Bool.and_eq_true] at h
    obtain ⟨later, post, earlier, rfl, a, b, c, free⟩ := selected_of_index h.2
    refine ⟨t :: later, post, earlier, rfl, a, b, c, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with eq | mem
    · subst u
      exact available_of_excludes h.1
    · exact free u mem

/-- A partial consumption needs a record. Empty and full consumption
can pass without consulting account five. A missing receipt word fails. -/
def selectAt (I v : Dg) (xs : List Past_) (start : Nat) (g : GuestMem) (A : Nat → Nat) (n : Nat) : Bool :=
  match wd g (A 2 + (aData + 376)) with
  | none => false
  | some t => if start < t.toNat ∧ wd g (A 1 + (aData + v3InboxSeq)) ≠ some t then
      selectedAt I v (keyOf_ g A 5) n xs else true

theorem selection_of_check {g : GuestMem} {A : Nat → Nat} {n : Nat}
    (h : selectAt I v xs start g A n = true) : Selection I v xs start g A := by
  intro t read lt ne
  simp only [selectAt, read, ite_eq_left (And.intro lt ne)] at h
  exact selected_of_index h

theorem numbered_of_sequence {ys : List Acc}
    (h : (List.range ys.length).all (fun i =>
      decide ((ys[i]?.bind fun x => x.w inSeq) = some (UInt64.ofNat (start+i)))) = true) :
    Numbered start ys := by
  intro i x atI
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp atI
  have word := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  rw [atI] at word
  exact word

def keepsOutbox (k : Dg) (r : Past_) : Bool :=
  decide (opcode r ≠ opClaimExit) || decide (key r 1 ≠ k) || decide (0 < balance (r.after k))

theorem survives_of_check (h : keepsOutbox k r = true) : Outbox.Survives k r := by
  intro claim same
  simpa [keepsOutbox, claim, same] using h

#assert_std_axioms posted_of_check available_of_excludes live_of_check selected_of_index
  selection_of_check numbered_of_sequence survives_of_check

end
end SolanaLift.SolanaSquared.Whole.Archive
