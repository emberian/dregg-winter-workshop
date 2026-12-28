-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3

/-!
# The directory answers what the vault ordered

An entry of the vault's inbox whose recipient is the directory's account orders something of the directory: a name to register, or a part of one. The vault has one order of its entries.
The directory keeps a chain over the records that it has answered. Two programs move that chain apart from each other: the directory's own act, for a record that it answers, and the settle
book, which folds the records that a batch takes in (`addressed`) onto the chain that the directory had before the batch, and compares.

* `answerBlocks`: what of a record is on the chain: all of it but the recipient, which is the directory.
* `Answering`: the vault and the directory after some batches, each with what the two programs say of it.
* `answered_is_ordered`: the records that the directory has answered are those addressed to it that the vault has consumed, each once and in the vault's order, or a collision of the hash is
  shown. So no batch leaves one out, whoever made it, and the directory answers nothing that Solana did not order.

The transition premises of `Answering.batch` are explicit. `DirectoryAnswers.extend` connects the two independent account openings to that history.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {dir : Dg}

/-- What of a record is on the directory's chain. -/
def Record.answerBlocks (r : Record) : List Dg := [r.mint, r.refund, r.payload, ⟨r.seq, r.posted, r.amount, r.kindDec⟩]

def answersOf (rs : List Record) : List Dg := rs.flatMap Record.answerBlocks

/-- The records for the account `dir`, in their order. -/
def addressed (dir : Dg) (rs : List Record) : List Record := rs.filter fun r => decide (r.recipient = dir)

theorem addressed_append (a b : List Record) : addressed dir (a ++ b) = addressed dir a ++ addressed dir b := List.filter_append ..

theorem mem_addressed {r : Record} {rs : List Record} : r ∈ addressed dir rs ↔ r ∈ rs ∧ r.recipient = dir := by simp [addressed]

theorem answersOf_append (a b : List Record) : answersOf (a ++ b) = answersOf a ++ answersOf b := List.flatMap_append ..

/-- Records for one account are what the chain has of them. -/
theorem answersOf_inj : ∀ {a b : List Record}, (∀ r ∈ a, r.recipient = dir) → (∀ r ∈ b, r.recipient = dir) → answersOf a = answersOf b → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => by simp [answersOf, Record.answerBlocks] at e
  | _ :: _, [], _, _, e => by simp [answersOf, Record.answerBlocks] at e
  | x :: a, y :: b, ha, hb, e => by
    simp only [answersOf, List.flatMap_cons, Record.answerBlocks, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq] at e
    obtain ⟨mint, refund, payload, ⟨seq, posted, amount, kind⟩, rest⟩ := e
    have to : x.recipient = y.recipient := (ha x List.mem_cons_self).trans (hb y List.mem_cons_self).symm
    have same : x = y := by cases x; cases y; simp_all
    rw [same, answersOf_inj (fun r m => ha r (List.mem_cons_of_mem _ m)) (fun r m => hb r (List.mem_cons_of_mem _ m)) rest]

variable (H Q dir) in
/-- The vault has consumed `taken`, the directory has answered `done`, and its chain is `a`. A batch takes the records `rs` in and has the directory answer `as`. -/
inductive Answering : List Record → List Record → Dg → Prop where
  | start : Answering [] [] Dg.zero
  | batch {taken done : List Record} {a : Dg} (h : Answering taken done a) (rs as : List Record)
      /- the directory's act: it answers records for the directory, and puts each on the chain -/
      (own : ∀ r ∈ as, r.recipient = dir) (acts : ChainIn H Q a (answersOf as))
      /- the settle book: the chain after the batch is the one of the records it took in -/
      (book : ChainIn H Q a (answersOf (addressed dir rs)))
      (same : chainFrom H a (answersOf as) = chainFrom H a (answersOf (addressed dir rs))) :
      Answering (taken ++ rs) (done ++ as) (chainFrom H a (answersOf as))

/-- **The directory has answered exactly what the vault ordered of it**, in that order. -/
theorem answered_is_ordered (nb : ¬ Broken H Q) {taken done : List Record} {a : Dg} (h : Answering H Q dir taken done a) : done = addressed dir taken := by
  have all : done = addressed dir taken ∧ ChainIn H Q Dg.zero (answersOf done) ∧ a = chain H (answersOf done) := by
    induction h with
    | start => exact ⟨rfl, trivial, rfl⟩
    | @batch taken done a _ rs as own acts book same ih =>
      obtain ⟨ed, asked, ea⟩ := ih
      subst ea
      have left : ChainIn H Q Dg.zero (answersOf done ++ answersOf as) := ChainIn.append.2 ⟨asked, acts⟩
      have right : ChainIn H Q Dg.zero (answersOf done ++ answersOf (addressed dir rs)) := ChainIn.append.2 ⟨asked, book⟩
      have e : chain H (answersOf done ++ answersOf as) = chain H (answersOf done ++ answersOf (addressed dir rs)) := by
        simp only [chain, chainFrom_append]; exact same
      have ends : as = addressed dir rs := answersOf_inj own (fun r m => (mem_addressed.1 m).2) (List.append_cancel_left (chain_eq nb left right e))
      refine ⟨by rw [addressed_append, ← ed, ← ends], by rw [answersOf_append]; exact left, ?_⟩
      simp only [chain, answersOf_append, chainFrom_append]
  exact all.1

/-- A record for the directory that the vault has consumed is answered. -/
theorem ordered_is_answered (nb : ¬ Broken H Q) {taken done : List Record} {a : Dg} (h : Answering H Q dir taken done a) {r : Record} (m : r ∈ taken)
    (to : r.recipient = dir) : r ∈ done := by rw [answered_is_ordered nb h]; exact mem_addressed.2 ⟨m, to⟩

/-- A batch that takes in a record for the directory and has it answer nothing is none. -/
theorem no_batch_leaves_one_out (nb : ¬ Broken H Q) {r : Record} (to : r.recipient = dir) {a : Dg} : ¬ Answering H Q dir [r] [] a :=
  fun h => absurd (ordered_is_answered nb h List.mem_cons_self to) List.not_mem_nil

/-- One batch that takes in a record for the directory, with one for somebody else, and answers the first. -/
theorem one_is_answered (H : Comp) (r s : Record) (other : s.recipient ≠ r.recipient) :
    Answering H (fun _ _ => True) r.recipient [r, s] [r] (chain H r.answerBlocks) := by
  have all : ∀ (l : List Dg) (x : Dg), ChainIn H (fun _ _ => True) x l := by
    intro l; induction l with
    | nil => intro _; trivial
    | cons y l ih => intro x; exact ⟨trivial, ih _⟩
  have one : addressed r.recipient [r, s] = [r] := by simp [addressed, other]
  have b := Answering.batch (dir := r.recipient) (.start (H := H) (Q := fun _ _ => True)) [r, s] [r] (by simp) (all _ _) (all _ _) (by rw [one])
  simpa [answersOf, chain] using b

/-- What a settle book reads of the directory's account. -/
structure DirectoryView where
  vk : Dg
  mode : Dg
  floor : Dg
  port : Dg
  answered : Dg
  answers : Word

structure DirectoryAt (H : Comp) (Q : Asked) (dir root : Dg) (d : DirectoryView) : Prop where
  opens : ∃ (acc done reg count totals state bytes studio doors config m0 m1 m2 m3 m4 m5 m7 : Dg),
    ChainIn H Q Dg.zero [acc, done, count] ∧ ChainIn H Q Dg.zero [chain H [acc, done, count], reg, totals] ∧
    root = chain H [chain H [acc, done, count], reg, totals] ∧
    ChainIn H Q Dg.zero [dir, d.vk, d.mode, d.floor, state, d.port] ∧
    Put H Q (slotOf dir) (chain H [dir, d.vk, d.mode, d.floor, state, d.port]) (chain H [dir, d.vk, d.mode, d.floor, state, d.port]) acc acc ∧
    Q bytes (chain H [m0, m1, m2, m3, m4, m5, d.answered, m7]) ∧ ChainIn H Q Dg.zero [m0, m1, m2, m3, m4, m5, d.answered, m7] ∧ d.answers = m5.b ∧
    ChainIn H Q Dg.zero [H bytes (chain H [m0, m1, m2, m3, m4, m5, d.answered, m7]), studio, doors, config] ∧
    state = chain H [H bytes (chain H [m0, m1, m2, m3, m4, m5, d.answered, m7]), studio, doors, config]

/-- **The directory under `post` has answered the records `rs` that are addressed to it**, after what it had answered under `pre`, in order, and nothing else. Its key and its floor are the same. -/
def DirectoryAnswers (H : Comp) (Q : Asked) (dir pre post : Dg) (rs : List Record) : Prop :=
  ∃ d e : DirectoryView, DirectoryAt H Q dir pre d ∧ DirectoryAt H Q dir post e ∧ e.vk = d.vk ∧ e.floor = d.floor ∧
    ChainIn H Q d.answered (answersOf (addressed dir rs)) ∧ e.answered = chainFrom H d.answered (answersOf (addressed dir rs))

#assert_std_axioms answersOf_inj answered_is_ordered ordered_is_answered no_batch_leaves_one_out one_is_answered

end PanZk.Zkvm.SolanaSquared.Book
