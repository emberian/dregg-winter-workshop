import PanZk.Zkvm.CyclePayment
import PanZk.Zkvm.CycleLanes

/-! # A journal head as a cycle program with a hash port

State: a four-word head and a sequence number. A step publishes a four-word
request. The new head is the first four words of the hash of the old
head and the request, and the sequence number grows by one without wrapping.

The hash is a port, not rows: `journalPort` names eight input words and
four output words, and the Step key constrains them through one Keccak row
of the proof system. `journalStep` holds the arithmetic rows.
`journal_sound` is about the emitted circuit with that port, for any
function in place of the hash. `CycleJournalEmit` writes both the circuit
and the port, and Rust loads both.
-/
namespace PanZk.Zkvm.CycleJournal
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter
open PanZk.Zkvm.CyclePayment (addRows addRows_iff)
open PanZk.Zkvm.CycleLanes (HashPort Hashed)
set_option autoImplicit false

/-- Words 0 to 3 are the head, 4 the sequence number, 5 to 8 the request,
    9 the constant one, 10 to 13 the next head and 14 the next sequence
    number. Inputs are the state and the request. Outputs are the state. -/
def journalStep : WordCircuit :=
  { numWords := 15, inputWords := 9, outputOffset := 10, outputWords := 5,
    andRows := WordAndRow.eqLin (WordLin.word 9) (WordLin.const 1#64) :: addRows 4 9 14,
    mulRows := [] }

/-- The next head is the hash of the head and the request. -/
def journalPort : HashPort := ⟨[0, 1, 2, 3, 5, 6, 7, 8], [10, 11, 12, 13]⟩

/-- The ports the `WPRG` header convention gives `journalStep`. -/
def journalPorts : Ports := ⟨[0, 1, 2, 3, 4], [10, 11, 12, 13, 14], [5, 6, 7, 8], []⟩

/-- Appending request `x` to a journal at `head` with sequence number `n`. -/
structure Appended (h : List Word → List Word) (s x t : List Word) : Prop where
  shape : s.length = 5 ∧ x.length = 4 ∧ t.length = 5
  head : t.take 4 = (h (s.take 4 ++ x)).take 4
  next : (t.getD 4 0).toNat = (s.getD 4 0).toNat + 1

/-- **Every satisfying trace appends one request.** For any function `h`
    in place of the hash, the registered relation of `journalStep` with
    `journalPort` relates `s`, `x` and `t` only if the new head is the first four words of
    `h` of the old head and the request and the sequence number grew by exactly
    one. -/
theorem journal_sound (h : List Word → List Word) (s x t : List Word)
    (rel : Hashed.Relation h journalStep journalPorts [journalPort] s x t) :
    Appended h s x t := by
  obtain ⟨w, ⟨sat, _, port⟩, rfl, rfl, rfl⟩ := rel
  have rows := sat.1
  simp only [journalStep, List.forall_mem_cons, WordAndRow.sat_eqLin_iff, WordLin.eval_word,
    WordLin.eval_const] at rows
  obtain ⟨one, add⟩ := rows
  have sum := (addRows_iff 4 9 14 w).1 add
  have unit : (w 9).toNat = 1 := by rw [one]; rfl
  have image := port journalPort (List.mem_singleton.2 rfl)
  refine ⟨by simp [journalPorts], ?_, ?_⟩
  · simpa [journalPorts, journalPort] using image
  · simp [journalPorts]
    omega

#assert_std_axioms journal_sound

open PanZk.Zkvm.CycleLanes (Lanes Block rollingFrom step_iff) in
/-- **A step of the registered journal appends `copies` requests.** The Step
    statement of `journalStep` with `journalPort` over `copies` lanes, the
    registration `tests/cycle_journal.rs` proves with, relates frames `g`
    and `f` only if `copies` consecutive appends lead from `g.state` to
    `f.state`, each request rolled into the digest. -/
theorem journal_step (h : List Word → List Word) (H : Compress) (copies : Nat)
    (pos : 0 < copies) (g f : Frame)
    (step : Lanes.Step h ⟨journalStep, journalPorts, [journalPort], copies⟩ H g f) :
    ∃ es : List Entry, es.length = copies ∧ Executed (Appended h) g.state es f.state ∧
      rollingFrom H g.digest es = f.digest := by
  obtain ⟨es, len, run, dig, _⟩ :=
    (step_iff h ⟨journalStep, journalPorts, [journalPort], copies⟩ H rfl pos g f).1 step
  exact ⟨es, len, run.mono fun s x t rel => journal_sound h s x t rel, dig⟩

#assert_std_axioms journal_step

/-- The port as Rust reads it: twelve little-endian 32-bit word indices,
    inputs then outputs. -/
def encodePort (p : HashPort) : ByteArray :=
  (p.input ++ p.output).foldl
    (fun out i => [0, 8, 16, 24].foldl (fun out k => out.push ((i >>> k) % 256).toUInt8) out)
    ByteArray.empty

end PanZk.Zkvm.CycleJournal
