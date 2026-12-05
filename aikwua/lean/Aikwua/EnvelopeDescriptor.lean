import Aikwua.Envelope
import Dsig.Emit.Relations

/-! # The envelope automaton as a dsig descriptor

`envDescriptor lt` is dsig's DFA routing descriptor (`compileDfaRoutingDescriptor`) for
`envDfa demoParams` over a trace of `2^lt` bytes. `envDescriptor_sound` composes dsig's
`compileDfaRoutingDescriptor_sound_and_complete` with `envDfa_accepts_iff`: a satisfying
assignment whose public symbol column holds an encoded batch followed by zeros means the batch is
within the envelope. `envDescriptor_complete` is the converse for the honest witness.

The demonstration's artifact `crates/aikwua-telemetry/artifacts/envelope.dsig.cbor` is
`envDescriptor 8` (batches of up to 128 samples), written by `lake exe aikwua-emit envelope 8
OUT`; `--check` compares instead of writing. -/

namespace Aikwua.Envelope

open Dsig.Automata (FinDfa finDfaAccepts dfaTransitionRows)
open Dsig.Ir (Sat TableAssignment CanonicalDescriptor)
open Dsig.Emit (compileDfaRoutingDescriptor compileDfaRoutingDescriptor_sound_and_complete
  dfaPubAssignment honestDfaWitness)
open Dsig.Piop (p61)

set_option autoImplicit false

/-- The demonstration's envelope: power at most 200/255 of full scale, and never more than four
consecutive intervals with interconnect utilisation above 64/255. Illustrative numbers. -/
def demoParams : Params := { powerCap := 200, linkHigh := 64, maxRun := 4 }

/-- `log2` of the delta table's rows: `11 × 256 = 2816` transitions fit in `2^12`. -/
def envLogDelta : Nat := 12

def envDescriptor (lt : Nat) : CanonicalDescriptor :=
  compileDfaRoutingDescriptor (envDfa demoParams) lt envLogDelta

theorem envDfa_numStates : (envDfa demoParams).numStates = 11 := rfl

theorem envDfa_rows_length (p : Params) :
    (dfaTransitionRows (envDfa p)).length = (envDfa p).numStates * 256 := by
  simp only [dfaTransitionRows, List.length_flatMap, List.length_map, List.length_range]
  show (List.map (fun _ => 256) (List.range (envDfa p).numStates)).sum = (envDfa p).numStates * 256
  generalize (envDfa p).numStates = k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; omega

theorem envDfa_rows_fit : (dfaTransitionRows (envDfa demoParams)).length ≤ 1 <<< envLogDelta := by
  rw [envDfa_rows_length, envDfa_numStates]; decide

private theorem trace_lt (lt : Nat) (hlt : lt ≤ 60) : (1 <<< lt) < p61 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  calc 2 ^ lt ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hlt
    _ < p61 := by decide

private theorem syms_alpha (ss : List Sample) (n : Nat) :
    ∀ a ∈ (encode ss ++ List.replicate n 0).map UInt8.toNat, a < (envDfa demoParams).alphabetSize := by
  intro a ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
  exact UInt8.toNat_lt b

private theorem syms_len (ss : List Sample) (n lt : Nat) (hlen : 2 * ss.length + n = 1 <<< lt) :
    ((encode ss ++ List.replicate n 0).map UInt8.toNat).length = 1 <<< lt := by
  simp [encode_length, hlen]

/-- **Soundness.** A satisfying assignment of `envDescriptor lt` whose public symbols are a batch
`ss`, encoded, followed by `n` zeros (filling the `2^lt` rows) means `ss` is within the
demonstration's envelope. -/
theorem envDescriptor_sound (lt : Nat) (hlt : lt ≤ 60) (ss : List Sample) (n : Nat)
    (hlen : 2 * ss.length + n = 1 <<< lt) (w : TableAssignment)
    (hsat : Sat (envDescriptor lt) (dfaPubAssignment ((encode ss ++ List.replicate n 0).map UInt8.toNat)) w) :
    Within demoParams ss :=
  (envDfa_accepts_iff demoParams ss n).mp
    ((compileDfaRoutingDescriptor_sound_and_complete (envDfa demoParams) (envDfa_wf demoParams)
      (by decide) (by decide) (by decide) lt envLogDelta (trace_lt lt hlt) envDfa_rows_fit
      _ (syms_len ss n lt hlen) (syms_alpha ss n)).1 w hsat)

/-- **Completeness.** A batch within the envelope has a satisfying assignment: dsig's honest
witness. -/
theorem envDescriptor_complete (lt : Nat) (hlt : lt ≤ 60) (ss : List Sample) (n : Nat)
    (hlen : 2 * ss.length + n = 1 <<< lt) (hin : Within demoParams ss) :
    Sat (envDescriptor lt) (dfaPubAssignment ((encode ss ++ List.replicate n 0).map UInt8.toNat))
      (honestDfaWitness (envDfa demoParams) lt ((encode ss ++ List.replicate n 0).map UInt8.toNat)) :=
  (compileDfaRoutingDescriptor_sound_and_complete (envDfa demoParams) (envDfa_wf demoParams)
    (by decide) (by decide) (by decide) lt envLogDelta (trace_lt lt hlt) envDfa_rows_fit
    _ (syms_len ss n lt hlen) (syms_alpha ss n)).2 ((envDfa_accepts_iff demoParams ss n).mpr hin)

/-! ## Instances of the hypotheses and of the conclusion

`Within` is not vacuous in either direction: a batch with a run of five high intervals is
outside it, and so is one with a power above the cap; a batch with runs of four is inside. -/

def hi : Sample := ⟨100, 200⟩
def lo : Sample := ⟨100, 10⟩

example : Within demoParams [hi, hi, hi, hi, lo, hi, hi, hi, hi] := by
  rw [← envDfa_accepts_iff demoParams _ 0]; decide

example : ¬ Within demoParams [lo, hi, hi, hi, hi, hi, lo] := by
  rw [← envDfa_accepts_iff demoParams _ 0]; decide

example : ¬ Within demoParams [lo, ⟨201, 0⟩, lo] := by
  rw [← envDfa_accepts_iff demoParams _ 0]; decide

end Aikwua.Envelope
