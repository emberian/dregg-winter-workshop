import PanZk.Passkey.ClientDataDfa
import Dsig.Emit.Relations

/-! # The clientDataJSON automaton as a descriptor

`cdjDescriptor lt` is dsig's DFA routing descriptor for `cdjDfa` over a trace of `2^lt` bytes. Its
delta table has `2^16` rows: the automaton's `253 × 256 = 64768` transitions and padding.
`cdjDescriptor_sound` composes dsig's `compileDfaRoutingDescriptor_sound_and_complete` with
`cdjDfa_sound`. The prover defers the public column `step.sym` to the committed bytes of the
clientDataJSON, followed by zeros.

`crates/panzk-passkey/artifacts/cdj_dfa.dsig.cbor` is `cdjDescriptor 8` (clientDataJSON up to
256 bytes) and `cdj_dfa_lt9.dsig.cbor` is `cdjDescriptor 9` (up to 512), both written by
`lake exe panzk-passkey-dfa-emit cdj-dfa LT OUT`; `--check` compares instead of writing. -/

namespace PanZk.Passkey.ClientDataDfa

open Dsig.Automata (FinDfa finDfaAccepts dfaTransitionRows)
open Dsig.Ir (Sat TableAssignment CanonicalDescriptor)
open Dsig.Emit (compileDfaRoutingDescriptor compileDfaRoutingDescriptor_sound_and_complete
  dfaPubAssignment)
open Dsig.Piop (p61)

set_option autoImplicit false

/-- `log2` of the delta table's rows. -/
def cdjLogDelta : Nat := 16

def cdjDescriptor (lt : Nat) : CanonicalDescriptor :=
  compileDfaRoutingDescriptor cdjDfa lt cdjLogDelta

theorem cdjDfa_rows_length : (dfaTransitionRows cdjDfa).length = numSt * 256 := by
  simp only [dfaTransitionRows, List.length_flatMap, List.length_map, List.length_range]
  show (List.map (fun _ => 256) (List.range numSt)).sum = numSt * 256
  generalize numSt = k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; omega

theorem cdjDfa_rows_fit : (dfaTransitionRows cdjDfa).length ≤ 1 <<< cdjLogDelta := by
  rw [cdjDfa_rows_length]; decide

/-- **The descriptor is sound for the client data checks.** A satisfying assignment of
`cdjDescriptor lt` whose public symbols are the clientDataJSON bytes followed by zeros, for a
clientDataJSON that passes limited verification, ends in something other than `0x00`, and an
origin of code points, means the clientDataJSON passes `clientDataOk`. -/
theorem cdjDescriptor_sound (lt : Nat) (hlt : lt ≤ 60) (cdj challenge : List UInt8)
    (origin : List Nat) (n : Nat) (hlen : cdj.length + n = 1 <<< lt) (w : TableAssignment)
    (hsat : Sat (cdjDescriptor lt) (dfaPubAssignment (cdj.map UInt8.toNat ++ List.replicate n 0)) w)
    (hlast : cdj.getLast? ≠ some 0) (horigin : ∀ c ∈ origin, c ≤ 0x10FFFF)
    (hlim : limitedVerify cdj challenge origin = true) :
    clientDataOk cdj challenge origin = true := by
  have htrace : (1 <<< lt) < p61 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    calc 2 ^ lt ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hlt
      _ < p61 := by decide
  have hsound := (compileDfaRoutingDescriptor_sound_and_complete cdjDfa cdjDfa_wf (by decide)
    (by decide) (by decide) lt cdjLogDelta htrace cdjDfa_rows_fit
    (cdj.map UInt8.toNat ++ List.replicate n 0) (by simpa using hlen) (by
      intro a ha
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at ha
      rcases ha with ⟨b, -, rfl⟩ | ⟨-, rfl⟩
      · exact UInt8.toNat_lt b
      · decide)).1 w hsat
  exact cdjDfa_sound cdj challenge origin n hsound hlast horigin hlim

end PanZk.Passkey.ClientDataDfa
