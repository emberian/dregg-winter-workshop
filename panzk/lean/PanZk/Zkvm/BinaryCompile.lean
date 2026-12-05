import PanZk.Zkvm.BinaryCircuit
import PanZk.Compile.Correct

/-! # The binary path, from the gate table to crepLang

`compile_sound` takes a satisfying assignment of the `F_p` descriptor of a fragment statement,
with a fully public column, to a crepLang evaluation. This is the same for the `GF(2)` gate
table that `crates/dsig-spine` checks, with nothing public at all: the input and output ports
are wires of the circuit, and their values are decoded from them.

* `encode_decodeState`: port words below `2^64` whose `ok` port is `0` or `1` are the encoding
  of the state `decodeState` reads from them.
* `binary_compile_sound`: if the wires satisfy the table of the statement's circuit and both
  `ok` ports hold `1`, then crepLang evaluates the statement from the state on the input rows
  to the state on the output rows and ends normally. A verifier that pins further port bits to
  public values learns that those bits of the two states are the public ones. -/

namespace PanZk.Zkvm.BinaryCircuit

open PanZk.Pancake PanZk.Compile
open Dsig.Compiler.RegionDescriptor Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- Port `k` of `ins` as a word, `0` past the last port. -/
def portWord {n : Nat} (ins : Fin n → Nat) (k : Nat) : Word :=
  if h : k < n then BitVec.ofNat 64 (ins ⟨k, h⟩) else 0

/-- The state whose encoding is `ins`: the variables, the cells, the clock, and `ok` from the
last port. -/
def decodeState (L : Layout) (ins : Fin (nPorts L) → Nat) : MSt where
  vars := (List.range L.nvars).map (portWord ins)
  mem := (List.range L.ncells).map fun j => portWord ins (L.nvars + j)
  clock := portWord ins (L.nvars + L.ncells)
  ok := portWord ins (L.nvars + L.ncells + 1) == 1

/-- The index of the `ok` port. -/
def okPort (L : Layout) : Fin (nPorts L) := ⟨L.nvars + L.ncells + 1, by simp [nPorts]⟩

theorem decodeState_shaped (L : Layout) (ins : Fin (nPorts L) → Nat) : (decodeState L ins).Shaped L :=
  ⟨by simp [decodeState], by simp [decodeState]⟩

theorem portWord_toNat {n : Nat} (ins : Fin n → Nat) (k : Nat) (hk : k < n) (hlt : ins ⟨k, hk⟩ < W64) :
    (portWord ins k).toNat = ins ⟨k, hk⟩ := by
  simp only [portWord, hk, ↓reduceDIte, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simpa [W64] using hlt)

theorem encode_decodeState (L : Layout) (ins : Fin (nPorts L) → Nat) (hlt : ∀ i, ins i < W64)
    (hok : ins (okPort L) = 0 ∨ ins (okPort L) = 1) : encode L (decodeState L ins) = ins := by
  funext i
  have hi := i.isLt
  simp only [nPorts] at hi
  unfold encode
  by_cases h1 : i.val < L.nvars
  · simp only [h1, ↓reduceIte, decodeState]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1]
    simp only [Option.map_some, Option.getD_some]
    exact portWord_toNat ins i.val i.isLt (hlt i)
  · by_cases h2 : i.val < L.nvars + L.ncells
    · simp only [h1, h2, ↓reduceIte, decodeState]
      have hj : i.val - L.nvars < L.ncells := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
      simp only [Option.map_some, Option.getD_some]
      rw [show L.nvars + (i.val - L.nvars) = i.val by omega]
      exact portWord_toNat ins i.val i.isLt (hlt i)
    · by_cases h3 : i.val = L.nvars + L.ncells
      · have : i = ⟨L.nvars + L.ncells, by simp [nPorts]⟩ := Fin.ext h3
        subst this
        simp only [h1, h2, ↓reduceIte, decodeState]
        exact portWord_toNat ins _ _ (hlt _)
      · have hie : i = okPort L := Fin.ext (by simp [okPort]; omega)
        subst hie
        simp only [h1, h2, h3, ↓reduceIte]
        simp only [decodeState]
        have hw := portWord_toNat ins (L.nvars + L.ncells + 1) (okPort L).isLt (hlt _)
        show (if portWord ins (L.nvars + L.ncells + 1) == 1 then 1 else 0) = ins (okPort L)
        rcases hok with h0 | h0
        · have : portWord ins (L.nvars + L.ncells + 1) ≠ 1 := by
            intro e; rw [e] at hw; simp [okPort] at hw h0; omega
          simp only [beq_iff_eq, this, ↓reduceIte, h0]
        · have : portWord ins (L.nvars + L.ncells + 1) = 1 := by
            apply BitVec.eq_of_toNat_eq; rw [hw]; simpa [okPort] using h0
          simp only [beq_iff_eq, this, ↓reduceIte, h0]

/-- Decoding the encoding of a shaped state gives back its variables, cells and clock: all that
`MSt.toCrep` reads. -/
theorem decodeState_encode (L : Layout) (t : MSt) (ht : t.Shaped L) :
    (decodeState L (encode L t)).vars = t.vars ∧ (decodeState L (encode L t)).mem = t.mem ∧
      (decodeState L (encode L t)).clock = t.clock := by
  have hw : ∀ k (hk : k < nPorts L), portWord (encode L t) k = BitVec.ofNat 64 (encode L t ⟨k, hk⟩) := by
    intro k hk; simp [portWord, hk]
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [decodeState, ht.1])
    intro i h1 h2
    have hi : i < L.nvars := by simpa [decodeState] using h1
    simp only [decodeState, List.getElem_map, List.getElem_range]
    rw [hw i (by simp [nPorts]; omega)]
    simp only [encode, hi, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    simp
  · apply List.ext_getElem (by simp [decodeState, ht.2])
    intro j h1 h2
    have hj : j < L.ncells := by simpa [decodeState] using h1
    simp only [decodeState, List.getElem_map, List.getElem_range]
    rw [hw (L.nvars + j) (by simp [nPorts]; omega)]
    simp only [encode, show ¬ (L.nvars + j < L.nvars) by omega, show L.nvars + j < L.nvars + L.ncells by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    simp
  · simp only [decodeState]
    rw [hw _ (by simp [nPorts])]
    simp only [encode]
    have h1 : ¬ (L.nvars + L.ncells < L.nvars) := by omega
    simp only [h1, Nat.lt_irrefl, ↓reduceIte]
    exact BitVec.eq_of_toNat_eq (by simp)

/-- The port words on the output rows of a circuit with `b` output words. -/
def outputWords (o : Nat → Bool) (len b : Nat) : Fin b → Nat := decodeWords o (len - 64 * b) b

theorem decodeWords_eq_of_bits {o : Nat → Bool} {first n : Nat} {v : Fin n → Nat} (hv : ∀ j, v j < W64)
    (h : ∀ d, d < 64 * n → o (first + d) = regionPinBit v d) : decodeWords o first n = v := by
  funext j
  apply (ofNat_inj (decodeWords_lt o first n j) (hv j)).mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hd : 64 * j.val + i < 64 * n := by have := j.isLt; omega
  have hb := h _ hd
  rw [regionPinBit_word v j i hi] at hb
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  rw [← hb]
  simp only [decodeWords, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  omega

/-- **Soundness of the binary path.** If the wires satisfy the binary table of the statement's
circuit, with its input rows holding themselves, and both `ok` ports hold `1`, then crepLang
evaluates the statement from the state on the input rows to the state on the output rows and
ends normally. -/
theorem binary_compile_sound (L : Layout) (amb : CrepState) (p : FStmt) (hwf : p.WF L)
    (hb : p.BoundsWord) (o x y : Nat → Bool)
    (hsat : RowSat (rows (regionGatesBit (fragRegion L p))) o o x y)
    (hokIn : decodeWords o 0 (nPorts L) (okPort L) = 1)
    (hokOut : outputWords o (regionGatesBit (fragRegion L p)).length (nPorts L) (okPort L) = 1) :
    Crep.evaluate p.toCrep ((decodeState L (decodeWords o 0 (nPorts L))).toCrep amb L.base) =
      .ok (none, (decodeState L (outputWords o (regionGatesBit (fragRegion L p)).length (nPorts L))).toCrep amb L.base) := by
  let ins := decodeWords o 0 (nPorts L)
  let sIn := decodeState L ins
  have hshaped := decodeState_shaped L ins
  obtain ⟨hlt, -, hOut⟩ := binary_region_eval (fragRegion L p) (fragRegion_isWord L p hwf hb) o x y hsat
  have henc : encode L sIn = ins := encode_decodeState L ins hlt (Or.inr hokIn)
  have heval := fragRegion_eval L p sIn hshaped hwf hb
  rw [henc] at heval
  have hwords : outputWords o (regionGatesBit (fragRegion L p)).length (nPorts L) = encode L (mexec L p true sIn) := by
    rw [← heval]
    exact decodeWords_eq_of_bits (fun j => by rw [heval]; exact encode_lt L _ j) (fun d hd => hOut d hd)
  have hok : (mexec L p true sIn).ok = true := by
    have h := hokOut
    rw [hwords] at h
    simp only [encode, okPort] at h
    have h1 : ¬ (L.nvars + L.ncells + 1 < L.nvars) := by omega
    have h2 : ¬ (L.nvars + L.ncells + 1 < L.nvars + L.ncells) := by omega
    have h3 : ¬ (L.nvars + L.ncells + 1 = L.nvars + L.ncells) := by omega
    simp only [h1, h2, h3, ↓reduceIte] at h
    cases hk : (mexec L p true sIn).ok
    · simp [hk] at h
    · rfl
  have hsound := mexec_sound L amb p sIn hwf hshaped hok
  rw [hwords]
  obtain ⟨hv, hm, hc⟩ := decodeState_encode L _ (mexec_shaped L p true sIn hshaped)
  simp only [MSt.toCrep] at hsound ⊢
  rw [hv, hm, hc]
  exact hsound

end PanZk.Zkvm.BinaryCircuit
