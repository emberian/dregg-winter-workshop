import PanZk.Passkey.ClientDataDfa
import PanZk.Passkey.DfaXorAndSound

/-! # The clientDataJSON automaton as XOR-AND rows

`cdjCircuit len` is `dfaCircuit cdjDfa` on `len` bytes padded to the `cdjMaxLen` symbols the automaton
reads, with the automaton's rejecting state as the sink. `panzk-passkey-dfa-emit cdj-xorand LEN`
prints it. `cdjCircuit_sound`: an assignment that satisfies it, makes its output `1` and holds a
clientDataJSON's bits on its input wires gives that clientDataJSON's checks (`clientDataOk`), with
the same side conditions as `cdjDfa_sound`. -/

namespace PanZk.Passkey.ClientDataXorAnd

open PanZk.Zkvm.XorAnd PanZk.Passkey.DfaXorAnd PanZk.Passkey.ClientDataDfa
open Dsig.Automata (FinDfa finDfaAccepts)

set_option autoImplicit false

/-- The rejecting state: absorbing and not accepting. -/
def sink : Nat := enc .dead

def cdjCircuit (len : Nat) : Circuit := dfaCircuit cdjDfa sink len (cdjMaxLen - len)

theorem sink_absorbs (a : Nat) : cdjDfa.step sink a = sink := by
  show enc (stepS true (dec (enc .dead)) (UInt8.ofNat a)) = enc .dead
  rw [dec_enc]
  rfl

/-- Little-endian bit forms holding the bits of `x` denote `x` modulo `2 ^ length`. -/
theorem bitsVal_of_testBit (w : Nat → Bool) : ∀ (bs : List Lin) (x : Nat),
    (∀ j (hj : j < bs.length), bs[j].val w = x.testBit j) → bitsVal w bs = x % 2 ^ bs.length
  | [], x, _ => by simp [bitsVal, Nat.mod_one]
  | b :: bs, x, h => by
    have h0 := h 0 (by simp)
    have ih := bitsVal_of_testBit w bs (x / 2) fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.testBit_succ] using this
    simp only [List.getElem_cons_zero, Nat.testBit_zero] at h0
    simp only [bitsVal, List.length_cons, ih, h0, Nat.pow_succ]
    have : x % (2 ^ bs.length * 2) = x % 2 + 2 * (x / 2 % 2 ^ bs.length) := by
      rw [Nat.mul_comm, Nat.mod_mul]
    rw [this]
    split <;> rename_i hb <;> simp at hb <;> omega

/-- The bytes the input wires hold, when they hold the bits of `cdj`. -/
theorem byteForms_bytes (w : Nat → Bool) (cdj : List UInt8)
    (hw : ∀ i (hi : i < cdj.length), ∀ j < 8, w (8 * i + j) = cdj[i].toNat.testBit j) :
    (byteForms cdj.length).map (bitsVal w) = cdj.map UInt8.toNat := by
  apply List.ext_getElem
  · simp [byteForms]
  · intro i h1 h2
    simp only [byteForms, List.getElem_map, List.getElem_range]
    have hi : i < cdj.length := by simpa [byteForms] using h1
    rw [bitsVal_of_testBit w _ cdj[i].toNat fun j hj => by
      simp only [List.length_map, List.length_range] at hj
      simpa using hw i hi j hj]
    simp only [List.length_map, List.length_range]
    exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)

/-- **The circuit gives the clientDataJSON checks.** -/
theorem cdjCircuit_sound (cdj challenge : List UInt8) (origin : List Nat)
    (w : Nat → Bool) (hsat : Sat (cdjCircuit cdj.length) w)
    (hout : ∀ o ∈ (cdjCircuit cdj.length).outputs, o.val w = true)
    (hw : ∀ i (hi : i < cdj.length), ∀ j < 8, w (8 * i + j) = cdj[i].toNat.testBit j)
    (hlast : cdj.getLast? ≠ some 0) (horigin : ∀ c ∈ origin, c ≤ 0x10FFFF)
    (hlim : limitedVerify cdj challenge origin = true) :
    clientDataOk cdj challenge origin = true := by
  have hacc := dfaCircuit_sound cdjDfa sink cdj.length (cdjMaxLen - cdj.length) cdjDfa_wf rfl sink_absorbs w hsat hout
  rw [byteForms_bytes w cdj hw] at hacc
  exact cdjDfa_sound cdj challenge origin _ hacc hlast horigin hlim

end PanZk.Passkey.ClientDataXorAnd
