import PanZk.Zkvm.TransitionExamples
import PanZk.Zkvm.CycleLanes

/-! # The mixer as a cycle program with published advice

`panzk_zkvm::word_ivc::WordIvc` registers a Lean `WPRG` with the header
convention and publishes its advice words: the declared inputs are the
state, the declared outputs the next state, and each advice index is a
published word, rolled into the digest at every application. The spined
node's transition stream registers `TransitionExamples.mixer` (the bytes
of `dsig-sheetpan/descriptors/transition_mixer.wprg`, `mixer_decode`)
this way with advice index 8, `copies` applications per block.

`mixer_relation` is that registration's relation, and `mixer_step` is a
Step of the registration over `copies` lanes: exactly `copies` mixer
updates, each publishing its message, rolled into the digest. The Step's
correspondence with the rows `work::step` emits is the lowering assumption
stated in `CycleLanes`.
-/
namespace PanZk.Zkvm.CycleMixer
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter
open PanZk.Zkvm.TransitionExamples (mixer mixer_iff)
open PanZk.Zkvm.CycleLanes (Lanes Block step_iff Hashed)
set_option autoImplicit false

/-- Words 0 to 3 are the state, 4 to 7 the next state, and word 8, the
    message, is published. -/
def mixerPorts : Ports := ⟨[0, 1, 2, 3], [4, 5, 6, 7], [8], []⟩

/-- One update of the feedback register by message `m`: the state shifts
    down a word and the new last word is `(a ⊕ m) ⊕ (b ∧ c)`. -/
def Mixed (s x t : List Word) : Prop :=
  ∃ a b c d m : Word, s = [a, b, c, d] ∧ x = [m] ∧ t = [b, c, d, (a ^^^ m) ^^^ (b &&& c)]

/-- **The registered relation is one mixer update.** A trace of `mixer`
    under `mixerPorts` starts at `s`, publishes `x` and ends at `t` exactly
    when `t` is `s` updated by the single published message. -/
theorem mixer_relation (s x t : List Word) :
    Relation mixer mixerPorts s x t ↔ Mixed s x t := by
  constructor
  · rintro ⟨w, sat, _, rfl, rfl, rfl⟩
    obtain ⟨h4, h5, h6, h7⟩ := (mixer_iff w).1 sat
    exact ⟨w 0, w 1, w 2, w 3, w 8, rfl, rfl, by simp [mixerPorts, h4, h5, h6, h7]⟩
  · rintro ⟨a, b, c, d, m, rfl, rfl, rfl⟩
    let w : Nat → Word := fun n => [a, b, c, d, b, c, d, (a ^^^ m) ^^^ (b &&& c), m].getD n 0
    exact ⟨w, (mixer_iff w).2 ⟨rfl, rfl, rfl, rfl⟩, by simp [mixerPorts], rfl, rfl, rfl⟩

#assert_std_axioms mixer_relation

/-- **A Step of the registered mixer is `copies` updates.** The Step
    statement of `mixer` under `mixerPorts` over `copies` lanes, no hash
    ports, relates frames `g` and `f` exactly when `copies` consecutive
    mixer updates lead from `g.state` to `f.state`, each update's message
    and state rolled into the digest from `g.digest` to `f.digest`, and
    `f.pub` is the last message. -/
theorem mixer_step (h : List Word → List Word) (H : Compress) (copies : Nat)
    (pos : 0 < copies) (g f : Frame) :
    Lanes.Step h ⟨mixer, mixerPorts, [], copies⟩ H g f ↔ Block Mixed H copies g f := by
  have e (s x t : List Word) : Hashed.Relation h mixer mixerPorts [] s x t ↔ Mixed s x t :=
    (Hashed.relation_nil h _ _ s x t).trans (mixer_relation s x t)
  refine (step_iff h ⟨mixer, mixerPorts, [], copies⟩ H rfl pos g f).trans ?_
  constructor <;> rintro ⟨es, len, run, dig, last⟩
  · exact ⟨es, len, run.mono fun s x t r => (e s x t).1 r, dig, last⟩
  · exact ⟨es, len, run.mono fun s x t r => (e s x t).2 r, dig, last⟩

#assert_std_axioms mixer_step

end PanZk.Zkvm.CycleMixer
