/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import PanZk.Zkvm.CycleJournal
import PanZk.Zkvm.CycleMerge

/-!
# Hash work in a tree: the join program of journal heads

A tree registration whose Step is `CycleJournal.journalStep` (a head, a count, one hashed append
to a step) needs a Join that takes two journals and leaves one. `workJoin` hashes the two heads
into the joined head through one port and adds the two counts without wrapping. So the count a
receipt states is the number of appends below it: each one a hash the Step key constrained.

* `workJoin_sound`: for any function in place of the hash, the registered join relation of the
  emitted circuit with its port relates two five-word states to a third only if the head is the
  hash of the two heads and the count is the sum of the two counts. It publishes nothing.
* `run_work`: a tree of Steps of `journalStep` and Joins of `workJoin` from the start `init`
  leaves a state reached by that many appends and joins (`Work`), and `Work.count` reads the
  number of appends off its count word when `init` counts from zero.
* `hash_work_tree`: the instance of `CycleSound.reaches` at the two emitted circuits. It inherits
  the undischarged `CycleSound.Residual`.

`lake exe cycle-hashwork-emit` writes the circuit and the port; `dsig-sheetpan`'s example
`fold129` registers them with `journalStep` over lanes and folds 129 Steps into one receipt.
-/
namespace PanZk.Zkvm.CycleHashWork
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter
open PanZk.Zkvm.CyclePayment (addRows addRows_iff)
open PanZk.Zkvm.CycleLanes (HashPort Hashed)
open PanZk.Zkvm.CycleJournal (journalStep journalPort journalPorts Appended journal_sound)
open PanZk.Zkvm.CycleMerge (leaves steps leaves_steps)
set_option autoImplicit false

/-- Words 0 to 3 are the left head, 4 the left count, 5 to 8 the right head, 9 the right count,
    10 to 13 the joined head and 14 the joined count. Inputs are the two states. Outputs are the
    joined state. -/
def workJoin : WordCircuit :=
  { numWords := 15, inputWords := 10, outputOffset := 10, outputWords := 5,
    andRows := addRows 4 9 14,
    mulRows := [] }

/-- The joined head is the hash of the left head and the right head. -/
def workJoinPort : HashPort := ⟨[0, 1, 2, 3, 5, 6, 7, 8], [10, 11, 12, 13]⟩

/-- The ports the join lowering derives from the header: two states of five words in, one out. -/
def workJoinPorts : Ports := ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14], [], []⟩

/-- Journals `l` and `r` joined into `t`. -/
structure Joined (h : List Word → List Word) (l r t : List Word) : Prop where
  shape : t.length = 5
  head : t.take 4 = (h (l.take 4 ++ r.take 4)).take 4
  count : (t.getD 4 0).toNat = (l.getD 4 0).toNat + (r.getD 4 0).toNat

/-- **Every satisfying trace joins the two journals.** For any function `h` in place of the hash,
    the registered join relation of `workJoin` with `workJoinPort` relates a five-word left state
    `l`, a right state `r` and `t` only if `t`'s head is the first four words of `h` of the two
    heads and its count is the sum of the two counts, as natural numbers. It publishes nothing. -/
theorem workJoin_sound (h : List Word → List Word) (l r x t : List Word) (len : l.length = 5)
    (rel : Hashed.Relation h workJoin workJoinPorts [workJoinPort] (l ++ r) x t) :
    x = [] ∧ Joined h l r t := by
  obtain ⟨w, ⟨sat, _, port⟩, hin, rfl, rfl⟩ := rel
  have sum := (addRows_iff 4 9 14 w).1 sat.1
  have image := port workJoinPort (List.mem_singleton.2 rfl)
  have split : [w 0, w 1, w 2, w 3, w 4] ++ [w 5, w 6, w 7, w 8, w 9] = l ++ r := by
    simpa [workJoinPorts] using hin
  obtain ⟨rfl, rfl⟩ := List.append_inj split (by simp [len])
  refine ⟨by simp [workJoinPorts], by simp [workJoinPorts], ?_, ?_⟩
  · simpa [workJoinPorts, workJoinPort] using image
  · simpa [workJoinPorts] using sum

#assert_std_axioms workJoin_sound

/-- Instance check, not a theorem about the construction: the emitted bytes of this one circuit
    decode back to it. -/
theorem workJoin_decode :
    decodeWordCircuitWprg (encodeWordCircuitWprg workJoin) = .ok workJoin := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

#assert_std_axioms workJoin_decode

/-- A journal reached from copies of `init` by `n` appends and any number of joins, in any tree
    shape. -/
inductive Work (h : List Word → List Word) (init : List Word) : List Word → Nat → Prop where
  | leaf : Work h init init 0
  | append {s x t n} : Work h init s n → Appended h s x t → Work h init t (n + 1)
  | join {l r t n m} : Work h init l n → Work h init r m → Joined h l r t → Work h init t (n + m)

theorem Work.length {h : List Word → List Word} {init t : List Word} {n : Nat}
    (w : Work h init t n) (len : init.length = 5) : t.length = 5 := by
  induction w with
  | leaf => exact len
  | append _ a _ => exact a.shape.2.2
  | join _ _ j _ _ => exact j.shape

/-- The count word of a journal that started at zero is the number of appends below it. -/
theorem Work.count {h : List Word → List Word} {init t : List Word} {n : Nat}
    (w : Work h init t n) (zero : (init.getD 4 0).toNat = 0) : (t.getD 4 0).toNat = n := by
  induction w with
  | leaf => exact zero
  | append _ a ih => rw [a.next, ih]
  | join _ _ j ihl ihr => rw [j.count, ihl, ihr]

/-- The registered join relation of the emitted circuit and its port. -/
def JoinRel (h : List Word → List Word) (l r x t : List Word) : Prop :=
  Hashed.Relation h workJoin workJoinPorts [workJoinPort] (l ++ r) x t

/-- A tree of Steps of `journalStep` and Joins of `workJoin` from `init` leaves a journal with one
    append for each Step. -/
theorem run_work (h : List Word → List Word) (init : List Word) (len : init.length = 5)
    {log : Log} {t : List Word}
    (run : Run (Hashed.Relation h journalStep journalPorts [journalPort]) (JoinRel h) (· = init)
      log t) :
    Work h init t (steps log) := by
  induction run with
  | leaf st => cases st; exact .leaf
  | step _ rel ih => exact .append ih (journal_sound h _ _ _ rel)
  | join _ _ rel ihl ihr => exact .join ihl ihr (workJoin_sound h _ _ _ _ (ihl.length len) rel).2

#assert_std_axioms Work.length Work.count run_work

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {k : KeyList ι} {p : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : CycleCounter.Counter} {coins : List LineFold.E}

/-- **The hash-work tree**, as the instance of `CycleSound.reaches` at the relations of the two
    emitted circuits. Outside the failure event the accepted state is a journal reached from
    copies of the registered start by one hashed append for each Step and one hashed join for
    each Join, and its count word is the number of Steps of the tree. Undischarged premise:
    `Residual`. -/
theorem hash_work_tree (h : List Word → List Word)
    (res : Residual (Hashed.Relation h journalStep journalPorts [journalPort]) (JoinRel h)
      L H G k p e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A (Hashed.Relation h journalStep journalPorts [journalPort]) (JoinRel h)
      L H G k p κ count coins)
    (init : List Word) (len : init.length = 5) (zero : (init.getD 4 0).toNat = 0)
    (start : ∀ s, e.start a s → s = init) :
    ∃ log : Log, log.digest L H G = f.digest ∧ leaves log + steps log = value count + 1 ∧
      Work h init f.state (steps log) ∧ (f.state.getD 4 0).toNat = steps log := by
  obtain ⟨log, n, run, d⟩ := reaches res ok clean
  have w := run_work h init len (run.weaken start)
  exact ⟨log, d, by rw [leaves_steps, n], w, w.count zero⟩

#assert_std_axioms hash_work_tree

end PanZk.Zkvm.CycleHashWork
