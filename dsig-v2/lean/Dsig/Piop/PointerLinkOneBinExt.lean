-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.PointerLinkOneEnd
import Dsig.Piop.PointerLinkBinExt
import Dsig.Piop.TwistEndToEndBinExt

/-!
# `Dsig.Piop.PointerLinkOneBinExt` — the one-part, one-host pointer link verifier model over `GF(2^320)`

`pointer_link_sound_binExt`: `PointerLinkOneEnd.pointer_link_sound` with `R = BinExt320`, the
challenges drawn from all `2^320` elements, the Rust node map `binNode` and the grid point
`g = binNode 2`. Every shape that `Shape.Valid` admits has `D + 1 ≤ 2^64` nodes (`D_bound`).

An instance with every hypothesis discharged. `exL` is a shape with one column and one entry bit,
one chunk of width `1`, and one lane with one port; `exL_valid` is decided. Over it, `exT` satisfies
the relation (`exT_good`). Its twin `exT'` differs in one host word, the port's value, and fails it
(`exT'_bad`, decided over the two possible pointers). `pointer_link_sound_example`: against the twin,
on at most `57` of every `2^320` challenge vectors in `BinExt320^36` does the model's verifier accept
with true claims, for any prover.
-/

namespace Dsig.Piop.PointerLink

namespace One

set_option autoImplicit false

open Dsig.Piop.Twist Dsig.BinField CommRingOps

theorem d_le_sum : ∀ ws : List Nat, ws.length ≤ (ws.map (2 ^ ·)).sum
  | [] => Nat.le_refl 0
  | w :: ws => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := d_le_sum ws
    have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega

theorem D_bound (L : Shape) (hL : L.Valid) : L.D + 1 ≤ 2 ^ 64 := by
  have h := Nat.le_trans (d_le_sum L.ws) hL.chunks64
  have : L.d ≤ 64 := h
  unfold Shape.D
  have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  omega

/-- **The pointer link's verifier model over `GF(2^320)`**: challenges drawn from all `2^320`
elements, the Rust node map, and the grid point `g = binNode 2`. -/
theorem pointer_link_sound_binExt (L : Shape) (hL : L.Valid) (T : Tables)
    (hT : ∀ q, T.tW q < 2 ^ 64 ∧ T.hW q < 2 ^ 64) (P : Prover BinExt320) (hbad : ¬ Good L T) :
    ((tuples BinExt320.elems L.N).filter (fun u => decide (V.Accepts L P binNode u ∧ V.ClaimsHold L T P u))).length
        * 2 ^ 320 ≤ errorNumerator L * (2 ^ 320) ^ L.N := by
  have h := pointer_link_sound binExt_char2 L hL T hT BinExt320.elems BinExt320.nodup_elems binNode binNode_zero
    binNode_one (binNode_distinct _ (D_bound L hL)) (binNode 2) binNode_two_ne_zero binNode_two_ne_one P hbad
  rwa [BinExt320.length_elems] at h

/-! ## An instance

One indexed part of one column (entry variables `1`, slot variables `6`), one chunk of width `1`, one
lane of four words with one port: `en` in word `0`, the value in word `1`, the address in word `2`. -/

/-- The shape. -/
def exL : Shape where
  wk := 1
  sv := 6
  tv := 7
  cols := [0]
  ws := [1]
  m := 0
  st := 8
  pv := 0
  ports := [(0, [1], 2)]

theorem exL_valid : exL.Valid where
  sv6 := by decide
  fits := by decide
  cols_ne := by decide
  col64 := by decide
  colTop := by decide
  colSlot := by decide
  colEntry := by decide
  ws_ne := by decide
  wsum := by decide
  w32 := by decide
  wd6 := by decide
  chunks64 := by decide
  aligned := by decide
  st6 := by decide
  ports_ne := by decide
  pvP := by decide
  valLen := by decide
  words := by
    intro p col hp hc
    have h : ∀ p, p < exL.P → ∀ col, col < exL.K + 1 → exL.colW p col < exL.lw := by decide
    exact h p hp col hc

theorem exL_N : exL.N = 36 := by decide

theorem exL_error : errorNumerator exL = 57 := by decide

/-- The part holds `42` in column `0` of entry `1`; the pointer word selects entry `1`, the port is
enabled and reads `(42, 1)`. -/
def exT : Tables where
  tW := fun q => if q = 1 then 42 else 7
  hW := fun q => if q = 0 then 1 else if q = 1 then 42 else if q = 2 then 1 else 0
  pW := fun _ => 2

/-- The same, with the port reading `43`. -/
def exT' : Tables where
  tW := exT.tW
  hW := fun q => if q = 0 then 1 else if q = 1 then 43 else if q = 2 then 1 else 0
  pW := exT.pW

theorem exT_words : ∀ q, exT'.tW q < 2 ^ 64 ∧ exT'.hW q < 2 ^ 64 := by
  intro q
  simp only [exT', exT]
  constructor <;> (repeat' split) <;> decide

/-- The honest tables satisfy the relation. -/
theorem exT_good : Good exL exT := by
  intro u hu p hp
  have hu0 : u = 0 := by simp [exL] at hu; omega
  have hp0 : p = 0 := by simp [exL, Shape.P] at hp; omega
  subst hu0 hp0
  exact ⟨1, by decide, by decide, fun _ => by decide⟩

/-- The twin misreads: no pointer makes the relation hold. -/
theorem exT'_bad : ¬ Good exL exT' := by
  intro h
  obtain ⟨σ, hσ, hch, hrd⟩ := h 0 (by decide) 0 (by decide)
  have key : ∀ σ, σ < 2 ^ exL.w → ¬ ((∀ i, i < exL.d → ∀ v, v < 2 ^ exL.wd i →
      (ptrWord exT' (0 + 2 ^ exL.pv * 0)).testBit (exL.off i + v) = decide (v = σ / 2 ^ exL.sh i % 2 ^ exL.wd i)) ∧
      ((hostWord exL exT' 0 (exL.enW 0)).testBit 0 = true → portTuple exL exT' 0 0 = entryTuple exL exT' σ)) := by
    decide
  exact key σ hσ ⟨hch, hrd⟩

/-- **The instance**: for the misreading twin, any prover is caught except on at most `57` in `2^320`
of the challenge vectors. -/
theorem pointer_link_sound_example (P : Prover BinExt320) :
    ((tuples BinExt320.elems 36).filter
        (fun u => decide (V.Accepts exL P binNode u ∧ V.ClaimsHold exL exT' P u))).length * 2 ^ 320
      ≤ 57 * (2 ^ 320) ^ 36 := by
  have h := pointer_link_sound_binExt exL exL_valid exT' exT_words P exT'_bad
  rwa [exL_N, exL_error] at h

#assert_std_axioms pointer_link_sound_binExt exL_valid exT_good exT'_bad pointer_link_sound_example

end One

end Dsig.Piop.PointerLink
