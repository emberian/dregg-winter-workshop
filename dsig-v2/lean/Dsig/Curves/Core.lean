import Dsig.Curves.Ed25519

/-!
# `Dsig.Curves.Core` — the Ed25519 verification predicate on numbers

`Core aEnc rEnc k s` is what a verifier of `(R, S)` under key `A` with challenge `k` checks,
stated on the four 256-bit numbers alone (no trace, no word layout):

* `aEnc` and `rEnc` decode (`Verify.DecodesTo`, RFC 8032 section 5.1.3) to points
  `A = (xA, yA)` and `R = (xR, yR)`;
* `s < L`;
* the double-scalar ladder of `[s] B + [k] (-A)` (`Ladder.ladder` over the table
  `O, B, -A, B - A` and the bit pairs of `s` and `k`, most significant first) ends at a projective
  representative of `R`: `Q.X - xR Q.Z = 0` and `Q.Y - yR Q.Z = 0`;
* neither `A` nor `R` has small order: `X([8] A) ≠ 0` and `X([8] R) ≠ 0`.

`core_of_circuit`: every trace satisfying the binary circuit `Ed25519.ed25519Circuit n` has
`Core` of its encodings, `k` and `S`. The prime-field sidecar circuit
(`Dsig.Sidecar.Ed25519`) concludes the same proposition, so a statement proved by either
prover is the same statement.
-/

namespace Dsig.Curves.Core

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Curves
open Dsig.Curves.Fp25519 Dsig.Curves.FpOps
open Dsig.Curves.FieldProg Dsig.Curves.Edwards Dsig.Curves.Ladder Dsig.Curves.Verify

set_option autoImplicit false

/-- The bit pairs `(s_i, k_i)` for `i = 255` down to `0`. -/
def scalarPairs (s k : Nat) : List (Bool × Bool) :=
  (List.range 256).reverse.map fun i => (s.testBit i, k.testBit i)

/-- The ladder of `[s] B + [k] (-A)` for the affine `A = (x, y)`. -/
def ladderOf (x y : F) (s k : Nat) : Pt :=
  ladder identity Bpt (negAff x y) (edAdd Bpt (negAff x y)) identity (scalarPairs s k)

/-- **The Ed25519 verification predicate.** -/
def Core (aEnc rEnc k s : Nat) : Prop :=
  ∃ xA yA xR yR : Nat, DecodesTo aEnc xA yA ∧ DecodesTo rEnc xR yR ∧ s < ellNat ∧
    (ladderOf (Fin.ofNat p xA) (Fin.ofNat p yA) s k).X - Fin.ofNat p xR *
        (ladderOf (Fin.ofNat p xA) (Fin.ofNat p yA) s k).Z = 0 ∧
    (ladderOf (Fin.ofNat p xA) (Fin.ofNat p yA) s k).Y - Fin.ofNat p yR *
        (ladderOf (Fin.ofNat p xA) (Fin.ofNat p yA) s k).Z = 0 ∧
    (Strict.times8 (Strict.aff (Fin.ofNat p xA) (Fin.ofNat p yA))).X ≠ 0 ∧
    (Strict.times8 (Strict.aff (Fin.ofNat p xR) (Fin.ofNat p yR))).X ≠ 0

/-! ## From the binary circuit -/

/-- Bit `i` of a limb list's value is bit `i % 64` of word `i / 64`. -/
theorem limbVal_testBit (w : Nat → BitVec 64) : ∀ (xs : List Nat) (i : Nat), i < 64 * xs.length →
    (limbVal w (wordsLin xs)).testBit i = bitOf (w (xs.getD (i / 64) 0)) (i % 64)
  | [], i, h => by simp at h
  | x :: xs, i, h => by
    simp only [wordsLin, List.map_cons, limbVal_cons, eval_word] at *
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (w x).isLt]
    by_cases hi : i < 64
    · simp only [hi, ↓reduceIte]
      rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      simp [bitOf, BitVec.getLsbD]
    · simp only [hi, ↓reduceIte]
      have h' : i - 64 < 64 * xs.length := by simp at h; omega
      rw [show (xs.map SlabLin.word) = wordsLin xs from rfl, limbVal_testBit w xs (i - 64) h']
      have e1 : i / 64 = (i - 64) / 64 + 1 := by omega
      have e2 : i % 64 = (i - 64) % 64 := by omega
      rw [e1, e2, List.getD_cons_succ]

theorem enc_testBit (w : Nat → BitVec 64) (b i : Nat) (hi : i < 256) :
    (limbVal w (wordsLin [b, b + 1, b + 2, b + 3])).testBit i = bitOf (w (b + i / 64)) (i % 64) := by
  rw [limbVal_testBit w _ i (by simpa using hi)]
  rcases (by omega : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3) with h | h | h | h <;>
    simp [h]

theorem bitPairs_scalarBits (w : Nat → BitVec 64) :
    bitPairs w scalarBits =
      scalarPairs (limbVal w (wordsLin [0, 1, 2, 3])) (limbVal w (wordsLin Ed25519.kWords)) := by
  simp only [bitPairs, scalarBits, scalarPairs, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi : i < 256 := by simpa using hi
  have e0 := enc_testBit w 0 i hi
  have e4 := enc_testBit w 4 i hi
  simp only [Nat.zero_add] at e0
  simp only [Function.comp, Ed25519.kWords, e0, e4]

/-- **The binary circuit and the predicate.** On every trace satisfying `ed25519Circuit n`, the
encodings of `A` (words 8..11) and `R` (12..15), `k` (4..7) and `S` (0..3) satisfy `Core`. -/
theorem core_of_circuit (n : Nat) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : (Ed25519.ed25519Circuit n).Sat pubIo w) :
    Core (limbVal w (wordsLin [8, 9, 10, 11])) (limbVal w (wordsLin [12, 13, 14, 15]))
      (limbVal w (wordsLin Ed25519.kWords)) (limbVal w (wordsLin [0, 1, 2, 3])) := by
  obtain ⟨_, _, hv, hs⟩ := Ed25519.ed25519Circuit_sound n h
  obtain ⟨dA, dR, hS, hX, hY⟩ := hv
  refine ⟨limbVal w (wordsLin xAw), limbVal w (wordsLin yAw), limbVal w (wordsLin xRw),
    limbVal w (wordsLin yRw), dA, dR, hS, ?_, ?_, hs.1, hs.2⟩
  · have e := bitPairs_scalarBits w
    simp only [ladderOf]
    rw [← e]; exact hX
  · have e := bitPairs_scalarBits w
    simp only [ladderOf]
    rw [← e]; exact hY

end Dsig.Curves.Core
