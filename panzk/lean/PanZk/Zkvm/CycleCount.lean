import PanZk.Zkvm.CyclePayment
import PanZk.Zkvm.CycleLanes

/-! # A public counter as a cycle program

State: four words. A step adds one to word 0, without wrapping, and carries
words 1 to 3. Nothing is published. Registered with a constant start, a
cycle of this program proves that the first word has grown by exactly the
cycle's count and the other three words are the start's.

`CycleCountEmit` writes `counterStep` to
`dsig-v2/crates/dsig-sheetpan/descriptors/cycle_counter.wprg`, which
`dsig-sheetpan/tests/counter_receipt.rs` registers with
`Program::from_lean_wprg` and `Cycle::register`.
-/
namespace PanZk.Zkvm.CycleCount
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter
open PanZk.Zkvm.CyclePayment (addRows addRows_iff)
open PanZk.Zkvm.CycleLanes (Hashed)
set_option autoImplicit false

/-- Words 0 to 3 are the state, 4 to 7 the next state and 8 the constant
    one. Inputs are the state; outputs are the next state. -/
def counterStep : WordCircuit :=
  { numWords := 9, inputWords := 4, outputOffset := 4, outputWords := 4,
    andRows := WordAndRow.eqLin (WordLin.word 8) (WordLin.const 1#64) ::
      WordAndRow.eqLin (WordLin.word 5) (WordLin.word 1) ::
      WordAndRow.eqLin (WordLin.word 6) (WordLin.word 2) ::
      WordAndRow.eqLin (WordLin.word 7) (WordLin.word 3) :: addRows 0 8 4,
    mulRows := [] }

/-- The ports the `WPRG` header convention gives `counterStep`. -/
def counterPorts : Ports := ⟨[0, 1, 2, 3], [4, 5, 6, 7], [], []⟩

/-- One increment of the first of four words. -/
structure Counted (s t : List Word) : Prop where
  shape : s.length = 4 ∧ t.length = 4
  first : (t.getD 0 0).toNat = (s.getD 0 0).toNat + 1
  rest : t.drop 1 = s.drop 1

/-- **Every satisfying trace counts once.** The registered relation of
    `counterStep` relates `s` and `t` only if `t` is `s` with its first
    word one larger as an integer; nothing is published. -/
theorem counter_sound (s x t : List Word) (rel : Relation counterStep counterPorts s x t) :
    Counted s t ∧ x = [] := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := rel
  have rows := sat.1
  simp only [counterStep, List.forall_mem_cons, WordAndRow.sat_eqLin_iff, WordLin.eval_word,
    WordLin.eval_const] at rows
  obtain ⟨one, c5, c6, c7, add⟩ := rows
  have sum := (addRows_iff 0 8 4 w).1 add
  have unit : (w 8).toNat = 1 := by rw [one]; rfl
  refine ⟨⟨by simp [counterPorts], ?_, ?_⟩, by simp [counterPorts]⟩
  · simp [counterPorts]
    omega
  · simp [counterPorts, c5, c6, c7]

#assert_std_axioms counter_sound

/-- **A run of `n` counts adds `n`.** Any execution of `Counted` steps from
    `s` ends in a state whose first word is `n` larger as an integer and
    whose other words are those of `s`. -/
theorem counted_run {s t : List Word} {es : List Entry}
    (run : Executed (fun s _ t => Counted s t) s es t) (len : s.length = 4) :
    (t.getD 0 0).toNat = (s.getD 0 0).toNat + es.length ∧ t.drop 1 = s.drop 1 ∧
      t.length = 4 := by
  induction run with
  | nil => exact ⟨by simp, rfl, len⟩
  | push _ step ih =>
    obtain ⟨f, r, _⟩ := ih
    refine ⟨?_, step.rest.trans r, step.shape.2⟩
    rw [step.first, f]
    simp only [List.length_cons]
    omega

#assert_std_axioms counted_run

open PanZk.Zkvm.CycleLanes (Lanes Block rollingFrom step_iff) in
/-- **A step of the registered counter counts `copies` times.** The Step
    statement of `counterStep` over `copies` lanes, no hash ports, relates
    frames `g` and `f` only if `copies` consecutive counts lead from
    `g.state` to `f.state`, each rolled into the digest with no published
    words. -/
theorem counter_step (h : List Word → List Word) (H : Compress) (copies : Nat)
    (pos : 0 < copies) (g f : Frame)
    (step : Lanes.Step h ⟨counterStep, counterPorts, [], copies⟩ H g f) :
    ∃ es : List Entry, es.length = copies ∧
      Executed (fun s _ t => Counted s t) g.state es f.state ∧
      rollingFrom H g.digest es = f.digest := by
  obtain ⟨es, len, run, dig, _⟩ :=
    (step_iff h ⟨counterStep, counterPorts, [], copies⟩ H rfl pos g f).1 step
  refine ⟨es, len, run.mono fun s x t rel => ?_, dig⟩
  exact (counter_sound s x t ((Hashed.relation_nil h _ _ s x t).1 rel)).1

#assert_std_axioms counter_step

end PanZk.Zkvm.CycleCount
