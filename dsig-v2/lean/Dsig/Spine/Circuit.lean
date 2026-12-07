import Dsig.Compiler.RegionDescriptor.CompileBit
import Dsig.Piop.TwistZeroCheck
import Dsig.Piop.TwistSumcheck
import Dsig.Spine.Batch
import Dsig.Spine.Wiring

/-! # `Dsig.Spine.Circuit` — boolean gate circuits checked over `GF(2)` on the spine

Hoists `GateRow`, `rows`, `RowSat`, `rowSat_eval`, `rowSat_complete`, and `binary_region_sound`
into `dsig-v2` as the canonical Lean specification that `crates/dsig-spine/src/circuit.rs` refines,
and proves the circuit coprocessor's soundness contract (`theorem-chain.md` #4 and #11):

* `rowDefect_eq_zero_iff`: in characteristic 2, the algebraic row defect
  `live · (o + c0 + c1x x + c1y y + c2 x y)` vanishes iff the live gate equation holds.
* `circuit_zero_check_sound`: if any live row fails, the weighted zero-check polynomial
  `mle (rowDefect rs o x y) τ` vanishes for at most `n · |S|^(n - 1)` points `τ ∈ S^n`.
* `circuit_sumcheck_sound`: at any `τ` where the zero-check polynomial is nonzero, a degree-3
  sumcheck for `Σ_r eq(τ, r) · rowDefect(r) = 0` accepts for at most `3 n · |S|^(n - 1)`
  challenge tuples `ρ ∈ S^n`. `circuit_sumcheck_sound_deg` proves the same for any degree `d`,
  and `circuit_sumcheck_deg4_sound` instantiates `d = 4`, the `DEGREE` of
  `crates/dsig-spine/src/circuit.rs:40` (error `4 n / |S|`); `deg3_verifier_rejects_honest_deg4_round`
  separates the two round checks.
* `circuit_contract`: if every live row defect is zero, every operand copy constraint holds
  (checked by `Dsig.Spine.Wiring`), and input rows hold `pin`, then `RowSat rs pin o x y` holds,
  and for a well-formed gate list `o` equals `evalGates pin gs`.
* Falsifiers: false gate output rejected, uncopied operands accept false output, `xor` vs `or`
  separation, and unweighted row defects cancelling in characteristic 2 while the weighted
  zero-check rejects them. -/

namespace Dsig.Spine.Circuit

open Dsig.Compiler.RegionDescriptor Dsig.Compiler.PanCatenaWeld
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

/-- One row of the binary gate table (`crates/dsig-spine/src/circuit.rs::CircuitRow`). -/
structure GateRow where
  live : Bool
  c0 : Bool
  c1x : Bool
  c1y : Bool
  c2 : Bool
  opx : Nat
  opy : Nat
  deriving DecidableEq, Repr

/-- `c0 + c1x x + c1y y + c2 x y` over `GF(2)`. -/
def GateRow.rhs (g : GateRow) (x y : Bool) : Bool :=
  g.c0 ^^ (g.c1x && x) ^^ (g.c1y && y) ^^ (g.c2 && x && y)

/-- Lower a compiler gate to its binary gate-table row. -/
def gateRow : Gate → GateRow
  | .inp => ⟨false, false, false, false, false, 0, 0⟩
  | .const b => ⟨true, b, false, false, false, 0, 0⟩
  | .and x y => ⟨true, false, false, false, true, x, y⟩
  | .xor x y => ⟨true, false, true, true, false, x, y⟩
  | .or x y => ⟨true, false, true, true, true, x, y⟩
  | .not x => ⟨true, true, true, false, false, x, x⟩

/-- The rows of a gate list. -/
def rows (gs : List Gate) : List GateRow := gs.map gateRow

theorem row_live (g : Gate) : (gateRow g).live = false ↔ g = .inp := by
  cases g <;> simp [gateRow]

theorem live_of_ne_inp {g : Gate} (h : g ≠ .inp) : (gateRow g).live = true := by
  cases g <;> simp_all [gateRow]

/-- On a gate that is not an input, the row's polynomial at the operand wires is the gate's value. -/
theorem row_rhs (pin : Nat → Bool) (acc : List Bool) (g : Gate) (h : g ≠ .inp) :
    (gateRow g).rhs (acc.getD (gateRow g).opx false) (acc.getD (gateRow g).opy false) = g.val pin acc := by
  cases g with
  | inp => exact absurd rfl h
  | const b => cases b <;> rfl
  | and x y =>
    simp only [gateRow, GateRow.rhs, Gate.val]
    cases acc.getD x false <;> cases acc.getD y false <;> rfl
  | xor x y =>
    simp only [gateRow, GateRow.rhs, Gate.val]
    cases acc.getD x false <;> cases acc.getD y false <;> rfl
  | or x y =>
    simp only [gateRow, GateRow.rhs, Gate.val]
    cases acc.getD x false <;> cases acc.getD y false <;> rfl
  | not x =>
    simp only [gateRow, GateRow.rhs, Gate.val]
    cases acc.getD x false <;> rfl

/-- The committed wires satisfy the binary gate table: every operand copy holds, every live row's
equation holds, and every input row holds `pin`. -/
def RowSat (rs : List GateRow) (pin : Nat → Bool) (o x y : Nat → Bool) : Prop :=
  ∀ (r : Nat) (h : r < rs.length),
    x r = o rs[r].opx ∧ y r = o rs[r].opy ∧
      (if rs[r].live then o r = rs[r].rhs (x r) (y r) else o r = pin r)

/-- The row's polynomial at any `x, y` that agree with earlier wires `acc` on every operand the
gate reads is the gate's value. -/
theorem row_rhs_wf (pin : Nat → Bool) (acc : List Bool) (g : Gate) (r : Nat) (h : g ≠ .inp)
    (hw : g.WFAt r) (x y : Bool)
    (hx : (gateRow g).opx < r → x = acc.getD (gateRow g).opx false)
    (hy : (gateRow g).opy < r → y = acc.getD (gateRow g).opy false) :
    (gateRow g).rhs x y = g.val pin acc := by
  cases g with
  | inp => exact absurd rfl h
  | const b => cases b <;> rfl
  | and a c => rw [hx hw.1, hy hw.2]; exact row_rhs pin acc _ h
  | xor a c => rw [hx hw.1, hy hw.2]; exact row_rhs pin acc _ h
  | or a c => rw [hx hw.1, hy hw.2]; exact row_rhs pin acc _ h
  | not a => rw [hx hw, hy hw]; exact row_rhs pin acc _ h

/-- **Soundness of `RowSat`.** Wires satisfying the table of a well-formed circuit are its values. -/
theorem rowSat_eval (gs : List Gate) (hwf : GatesWF gs) (pin : Nat → Bool) (o x y : Nat → Bool)
    (hsat : RowSat (rows gs) pin o x y) :
    ∀ r, r < gs.length → o r = (evalGates pin gs).getD r false := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro hr
    have hr' : r < (rows gs).length := by simp [rows, hr]
    obtain ⟨hx, hy, heq⟩ := hsat r hr'
    have hrow : (rows gs)[r] = gateRow gs[r] := by simp [rows]
    rw [hrow] at hx hy heq
    rw [evalGates_getD pin gs r hr]
    by_cases hinp : gs[r] = .inp
    · have hl : (gateRow gs[r]).live = false := (row_live _).mpr hinp
      simp only [hl, Bool.false_eq_true, ↓reduceIte] at heq
      rw [heq, hinp]
      show pin r = pin ((evalGates pin gs).take r).length
      rw [List.length_take, evalGates_length]
      congr 1; omega
    · simp only [live_of_ne_inp hinp, ↓reduceIte] at heq
      rw [heq]
      apply row_rhs_wf pin _ _ r hinp (hwf r hr)
      · intro hlt; rw [hx, take_getD _ hlt, ih _ hlt (by omega)]
      · intro hlt; rw [hy, take_getD _ hlt, ih _ hlt (by omega)]

/-- Default dead row past the end of the table. -/
def noRow : GateRow := ⟨false, false, false, false, false, 0, 0⟩

/-- Honest wires: the circuit's values and the operand copies they induce. -/
def honest (gs : List Gate) (pin : Nat → Bool) : (Nat → Bool) × (Nat → Bool) × (Nat → Bool) :=
  let o := fun r => (evalGates pin gs).getD r false
  (o, fun r => o ((rows gs).getD r noRow).opx, fun r => o ((rows gs).getD r noRow).opy)

/-- **Completeness of `RowSat`.** The honest wires of a well-formed circuit satisfy its table. -/
theorem rowSat_complete (gs : List Gate) (hwf : GatesWF gs) (pin : Nat → Bool) :
    RowSat (rows gs) pin (honest gs pin).1 (honest gs pin).2.1 (honest gs pin).2.2 := by
  intro r hr
  have hr0 : r < gs.length := by simpa [rows] using hr
  have hrow : (rows gs)[r] = gateRow gs[r] := by simp [rows]
  have hget : (rows gs).getD r noRow = gateRow gs[r] := by
    simp [List.getD_eq_getElem?_getD, rows, hr0]
  refine ⟨by simp only [honest, hget, hrow], by simp only [honest, hget, hrow], ?_⟩
  rw [hrow]
  simp only [honest, hget]
  rw [evalGates_getD pin gs r hr0]
  by_cases hinp : gs[r] = .inp
  · have hl : (gateRow gs[r]).live = false := (row_live _).mpr hinp
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    rw [hinp]
    show pin ((evalGates pin gs).take r).length = pin r
    rw [List.length_take, evalGates_length]
    congr 1; omega
  · simp only [live_of_ne_inp hinp, ↓reduceIte]
    apply (row_rhs_wf pin _ _ r hinp (hwf r hr0) _ _ ?_ ?_).symm
    · intro hlt; rw [take_getD _ hlt]
    · intro hlt; rw [take_getD _ hlt]

/-- **Soundness for a word region.** -/
theorem binary_region_sound {a b : Nat} (r : Region a b) (hr : r.IsWord)
    (ins : Fin a → Nat) (hin : ∀ i, ins i < W64) (outs : Fin b → Nat) (hout : ∀ j, outs j < W64)
    (o x y : Nat → Bool) (hsat : RowSat (rows (regionGatesBit r)) (regionPinBit ins) o x y)
    (hio : ∀ d, d < 64 * b → o ((regionGatesBit r).length - 64 * b + d) = regionPinBit outs d) :
    outs = r.eval ins := by
  obtain ⟨_, hwf, _, hlen, _, hOut, hlt⟩ := regionGatesBit_facts r hr ins hin
  have heval := rowSat_eval (regionGatesBit r) hwf (regionPinBit ins) o x y hsat
  funext j
  apply (ofNat_inj (hout j) (hlt j)).mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hd : 64 * j.val + i < 64 * b := by have := j.isLt; omega
  have h1 := hio _ hd
  rw [heval _ (by omega)] at h1
  have h2 : bv (regionPinBit ins) (regionGatesBit r) ((regionGatesBit r).length - 64 * b + (64 * j.val + i)) =
      regionPinBit (r.eval ins) (64 * j.val + i) := hOut _ hd
  unfold bv at h2
  rw [h2, regionPinBit_word outs j i hi, regionPinBit_word (r.eval ins) j i hi] at h1
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, h1]

/-! ## Algebraic row defect and zero-check soundness over characteristic-2 domains -/

section Algebraic

variable {R : Type}

/-- Embedding of `Bool` into `R`: `false ↦ 0`, `true ↦ 1`. -/
def b2r [CommRingOps R] (b : Bool) : R := if b then one else zero

/-- Ring evaluation of `c0 + c1x x + c1y y + c2 x y` (`crates/dsig-spine/src/circuit.rs`). -/
def rhsR [CommRingOps R] (g : GateRow) (x y : R) : R :=
  add (add (add (b2r g.c0) (mul (b2r g.c1x) x)) (mul (b2r g.c1y) y)) (mul (b2r g.c2) (mul x y))

/-- Algebraic defect of row `r`: `live · (o + c0 + c1x x + c1y y + c2 x y)` (characteristic 2). -/
def rowDefect [CommRingOps R] (rs : List GateRow) (o x y : Nat → Bool) (r : Nat) : R :=
  let g := rs.getD r noRow
  mul (b2r g.live) (add (b2r (o r)) (rhsR g (b2r (x r)) (b2r (y r))))

/-- The operand copy constraints of `rs` on a flat spine table where `o`, `x`, `y` sit at
`posO r`, `posX r`, `posY r`. -/
def copyConstraints (rs : List GateRow) (posO posX posY : Nat → Nat) : List (Wiring.Constraint R) :=
  (List.range rs.length).flatMap fun r =>
    let g := rs.getD r noRow
    [.equal (posX r) (posO g.opx), .equal (posY r) (posO g.opy)]

/-- `b2r` preserves `Bool.and` in any lawful commutative ring. -/
theorem b2r_and [LawfulCommRing R] (a b : Bool) : (b2r (a && b) : R) = mul (b2r a) (b2r b) := by
  cases a <;> cases b <;> simp [b2r, zero_mul, mul_zero, one_mul]

/-- `b2r` preserves `Bool.xor` in characteristic 2 (`add one one = zero`). -/
theorem b2r_xor [LawfulCommRing R] (hchar2 : (add one one : R) = zero) (a b : Bool) :
    (b2r (a ^^ b) : R) = add (b2r a) (b2r b) := by
  cases a <;> cases b <;> simp [b2r, zero_add, add_zero, hchar2]

/-- `rhsR` on embedded bits equals the embedded boolean `GateRow.rhs` in characteristic 2. -/
theorem rhsR_b2r [LawfulCommRing R] (hchar2 : (add one one : R) = zero) (g : GateRow) (x y : Bool) :
    (rhsR g (b2r x) (b2r y) : R) = b2r (g.rhs x y) := by
  unfold rhsR GateRow.rhs
  rw [← b2r_and g.c1x x, ← b2r_and g.c1y y, ← b2r_and x y, ← b2r_and g.c2 (x && y),
    ← b2r_xor hchar2, ← b2r_xor hchar2, ← b2r_xor hchar2]
  simp [Bool.and_assoc]

/-- In characteristic 2 with `1 ≠ 0`, `rowDefect` vanishes at row `r < rs.length` iff the live
gate equation holds. -/
theorem rowDefect_eq_zero_iff [LawfulCommRing R] (hchar2 : (add one one : R) = zero)
    (hne : (one : R) ≠ zero) (rs : List GateRow) (o x y : Nat → Bool) {r : Nat} (hr : r < rs.length) :
    (rowDefect rs o x y r : R) = zero ↔ (rs[r].live = true → o r = rs[r].rhs (x r) (y r)) := by
  have hget : rs.getD r noRow = rs[r] := by simp [List.getD_eq_getElem?_getD, hr]
  unfold rowDefect
  dsimp only
  rw [hget, rhsR_b2r hchar2, ← b2r_xor hchar2]
  cases hlive : rs[r].live
  · simp [b2r, zero_mul]
  · simp only [b2r, ↓reduceIte, one_mul, true_implies]
    cases ho : o r <;> cases hrhs : rs[r].rhs (x r) (y r) <;> simp [hne]

/-- **Circuit coprocessor contract (`theorem-chain.md` #4).** If every row defect vanishes (as
certified by the zero-check sumcheck), every operand copy constraint holds on the committed bit
table (as certified by `Dsig.Spine.Wiring`), and input rows hold `pin`, then `RowSat` holds. -/
theorem circuit_contract [LawfulCommRing R] (hchar2 : (add one one : R) = zero)
    (hne : (one : R) ≠ zero) (rs : List GateRow) (pin o x y : Nat → Bool)
    (hrows : ∀ r, r < rs.length → (rowDefect rs o x y r : R) = zero)
    (hcopies : ∀ r, (h : r < rs.length) → x r = o rs[r].opx ∧ y r = o rs[r].opy)
    (hinp : ∀ r, (h : r < rs.length) → rs[r].live = false → o r = pin r) :
    RowSat rs pin o x y := by
  intro r hr
  obtain ⟨hx, hy⟩ := hcopies r hr
  refine ⟨hx, hy, ?_⟩
  cases hlive : rs[r].live
  · simp [hinp r hr hlive]
  · simp [((rowDefect_eq_zero_iff hchar2 hne rs o x y hr).mp (hrows r hr)) hlive]

/-- **Circuit contract composed with `copyConstraints` on a spine bit table.** -/
theorem circuit_contract_on_table [LawfulCommRing R] (hchar2 : (add one one : R) = zero)
    (hne : (one : R) ≠ zero) (rs : List GateRow) (m : Nat → Bool) (posO posX posY : Nat → Nat)
    (pin : Nat → Bool)
    (hrows : ∀ r, r < rs.length → (rowDefect rs (m ∘ posO) (m ∘ posX) (m ∘ posY) r : R) = zero)
    (hwiring : ∀ c ∈ (copyConstraints rs posO posX posY : List (Wiring.Constraint R)),
      c.Holds (fun p => b2r (m p)))
    (hinp : ∀ r, (h : r < rs.length) → rs[r].live = false → m (posO r) = pin r) :
    RowSat rs pin (m ∘ posO) (m ∘ posX) (m ∘ posY) := by
  have b2r_inj : ∀ a b : Bool, (b2r a : R) = b2r b → a = b := by
    intro a b h
    cases a <;> cases b
    · rfl
    · simp [b2r] at h; exact absurd h.symm hne
    · simp [b2r] at h; exact absurd h hne
    · rfl
  apply circuit_contract hchar2 hne rs pin (m ∘ posO) (m ∘ posX) (m ∘ posY) hrows _ hinp
  intro r hr
  have hget : rs.getD r noRow = rs[r] := by simp [List.getD_eq_getElem?_getD, hr]
  have hx_mem : Wiring.Constraint.equal (posX r) (posO rs[r].opx) ∈
      (copyConstraints rs posO posX posY : List (Wiring.Constraint R)) := by
    unfold copyConstraints
    rw [List.mem_flatMap]
    exact ⟨r, List.mem_range.mpr hr, by rw [hget]; simp⟩
  have hy_mem : Wiring.Constraint.equal (posY r) (posO rs[r].opy) ∈
      (copyConstraints rs posO posX posY : List (Wiring.Constraint R)) := by
    unfold copyConstraints
    rw [List.mem_flatMap]
    exact ⟨r, List.mem_range.mpr hr, by rw [hget]; simp⟩
  exact ⟨b2r_inj _ _ (hwiring _ hx_mem), b2r_inj _ _ (hwiring _ hy_mem)⟩

end Algebraic

section Soundness

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **Zero-check soundness for the gate table.** If any live row fails (`o r ≠ rhs`), the weighted
zero-check `Σ_r eq(τ, r) · rowDefect(r) = mle (rowDefect ...) τ` vanishes for at most
`n · |S|^(n - 1)` points `τ ∈ S^n` (`2^n ≥ rs.length`). -/
theorem circuit_zero_check_sound (S : List R) (hS : S.Nodup)
    (hchar2 : (add one one : R) = zero) (hne : (one : R) ≠ zero)
    (rs : List GateRow) (o x y : Nat → Bool) (n : Nat) (hn : rs.length ≤ 2 ^ n)
    (hbad : ∃ (r : Nat) (hr : r < rs.length), rs[r].live = true ∧ o r ≠ rs[r].rhs (x r) (y r)) :
    ((tuples S n).filter fun τ => decide (mle (rowDefect rs o x y) τ = zero)).length * S.length
      ≤ n * S.length ^ n := by
  obtain ⟨r, hr, hlive, hfail⟩ := hbad
  have hdef : (rowDefect rs o x y r : R) ≠ zero := fun h0 =>
    hfail (((rowDefect_eq_zero_iff hchar2 hne rs o x y hr).mp h0) hlive)
  have hex : ∃ v, v ∈ ([rowDefect rs o x y] : List (Nat → R)) ∧ ∃ i, i < 2 ^ n ∧ v i ≠ zero :=
    ⟨rowDefect rs o x y, List.mem_singleton.mpr rfl, r, Nat.lt_of_lt_of_le hr hn, hdef⟩
  have h := batched_zero_count S hS (rowDefect rs o x y) [] n hex
  have hcongr : ((tuples S n).filter fun τ => decide (mle (rowDefect rs o x y) τ = zero)) =
      (tuples S (n + ([] : List (Nat → R)).length)).filter (fun rs' => decide
        (linComb (mle (rowDefect rs o x y) (rs'.take n))
          (([] : List (Nat → R)).map (fun v => mle v (rs'.take n))) (rs'.drop n) = zero)) := by
    show ((tuples S n).filter _) = (tuples S n).filter _
    apply List.filter_congr
    intro τ hτ
    have hlen := Wiring.length_of_mem_tuples S n τ hτ
    rw [List.take_of_length_le (Nat.le_of_eq hlen)]
    rfl
  rw [hcongr]
  exact h

/-- **Sum-check soundness for the degree-3 gate zero-check.** At any `τ` where
`Tsum [] = mle (rowDefect rs o x y) τ ≠ 0`, any prover strategy `P` passes the `n`-round degree-3
sumcheck claiming `0` on at most `3 n · |S|^(n - 1)` challenge tuples `ρ ∈ S^n`. -/
theorem circuit_sumcheck_sound (S : List R) (hS : S.Nodup) (n : Nat)
    (Tsum : List R → R) (G : List R → UniPoly R)
    (hG : ∀ pref r, pref.length < n → (G pref).eval r = Tsum (pref ++ [r]))
    (hdeg : ∀ pref, pref.length < n → (G pref).coeffs.length ≤ 4)
    (hsum : ∀ pref, pref.length < n → Tsum pref = add (Tsum (pref ++ [zero])) (Tsum (pref ++ [one])))
    (P : List R → UniPoly R) (hfalse : zero ≠ Tsum []) :
    ((tuples S n).filter
        (fun ρ => decide (scRun P (fun _ => 3) [] zero ρ = some (Tsum ρ)))).length * S.length
      ≤ (3 * n) * S.length ^ n := by
  have h := sumcheck_sound S hS n (fun _ => 3) Tsum G hG hdeg hsum P zero hfalse
  rw [degSum_const _ 3 n 0 (fun _ _ => rfl), Nat.mul_comm n 3] at h
  exact h

/-- **Sum-check soundness for a degree-`d` gate zero-check.** The general form of
`circuit_sumcheck_sound`: at any `τ` where `Tsum [] ≠ 0`, any prover strategy `P` passes the
`n`-round degree-`d` sumcheck claiming `0` on at most `d n · |S|^(n - 1)` tuples `ρ ∈ S^n`. -/
theorem circuit_sumcheck_sound_deg (S : List R) (hS : S.Nodup) (d n : Nat)
    (Tsum : List R → R) (G : List R → UniPoly R)
    (hG : ∀ pref r, pref.length < n → (G pref).eval r = Tsum (pref ++ [r]))
    (hdeg : ∀ pref, pref.length < n → (G pref).coeffs.length ≤ d + 1)
    (hsum : ∀ pref, pref.length < n → Tsum pref = add (Tsum (pref ++ [zero])) (Tsum (pref ++ [one])))
    (P : List R → UniPoly R) (hfalse : zero ≠ Tsum []) :
    ((tuples S n).filter
        (fun ρ => decide (scRun P (fun _ => d) [] zero ρ = some (Tsum ρ)))).length * S.length
      ≤ (d * n) * S.length ^ n := by
  have h := sumcheck_sound S hS n (fun _ => d) Tsum G hG hdeg hsum P zero hfalse
  rw [degSum_const _ d n 0 (fun _ _ => rfl), Nat.mul_comm n d] at h
  exact h

/-- **`DEGREE = 4` gate sumcheck (`circuit_sumcheck_deg4_sound`, `circuit.rs:40`).** The verifier
of `crates/dsig-spine/src/circuit.rs` accepts round messages with up to `5` coefficients; for a
false claim it accepts at most `4 n · |S|^(n - 1)` of the `|S|^n` challenge tuples. -/
theorem circuit_sumcheck_deg4_sound (S : List R) (hS : S.Nodup) (n : Nat)
    (Tsum : List R → R) (G : List R → UniPoly R)
    (hG : ∀ pref r, pref.length < n → (G pref).eval r = Tsum (pref ++ [r]))
    (hdeg : ∀ pref, pref.length < n → (G pref).coeffs.length ≤ 5)
    (hsum : ∀ pref, pref.length < n → Tsum pref = add (Tsum (pref ++ [zero])) (Tsum (pref ++ [one])))
    (P : List R → UniPoly R) (hfalse : zero ≠ Tsum []) :
    ((tuples S n).filter
        (fun ρ => decide (scRun P (fun _ => 4) [] zero ρ = some (Tsum ρ)))).length * S.length
      ≤ (4 * n) * S.length ^ n :=
  circuit_sumcheck_sound_deg S hS 4 n Tsum G hG hdeg hsum P hfalse

end Soundness

/-- **Degree separation (`deg3_verifier_rejects_honest_deg4_round`).** The degree-3 round check
that `circuit_sumcheck_sound` models is a different verifier from `circuit.rs` (`DEGREE = 4`):
the round message `X^4` (`5` coefficients, sum over `{0,1}` equal to the claim `1`) is accepted
by the degree-4 check and rejected by the degree-3 check, so the degree-3 theorem does not
describe the deployed verifier and the degree-4 bound `4 n / |S|` is the one that applies. -/
theorem deg3_verifier_rejects_honest_deg4_round :
    let P : List Int → UniPoly Int := fun _ => ⟨[0, 0, 0, 0, 1]⟩
    scRun P (fun _ => 3) [] 1 [5] = none ∧ scRun P (fun _ => 4) [] 1 [5] = some 625 := by
  decide

/-! ## Falsifiers -/

/-- The circuit `o2 = o0 and o1` on inputs `1, 1`. -/
def falsifierGates : List Gate := [.inp, .inp, .and 0 1]
def falsifierPin : Nat → Bool := fun _ => true

/-- Honest wires produce `1` on row 2. -/
theorem falsifier_honest_and : (honest falsifierGates falsifierPin).1 2 = true := by decide

/-- Claiming `0` on the output row violates `RowSat`, whatever `x, y` are. -/
theorem falsifier_false_output_rejected (x y : Nat → Bool) :
    ¬ RowSat (rows falsifierGates) falsifierPin (fun r => r != 2) x y := by
  intro h
  obtain ⟨hx, hy, he⟩ := h 2 (by decide)
  simp [rows, falsifierGates, gateRow, GateRow.rhs] at hx hy he
  rw [hx, hy] at he
  simp at he

/-- Dropping the operand copies accepts the false output `0` on row 2. -/
theorem falsifier_uncopied_operands_accept_false_output :
    let o : Nat → Bool := fun r => r != 2
    let x : Nat → Bool := fun _ => false
    (∀ (r : Nat) (h : r < (rows falsifierGates).length),
        if (rows falsifierGates)[r].live then o r = (rows falsifierGates)[r].rhs (x r) (x r)
        else o r = falsifierPin r) ∧
      o 2 ≠ (evalGates falsifierPin falsifierGates).getD 2 false := by
  decide

/-- The `c2` selector separates `xor` from `or` on `(true, true)`. -/
theorem falsifier_xor_is_not_or :
    (gateRow (.xor 0 1)).rhs true true = false ∧ (gateRow (.or 0 1)).rhs true true = true := by
  decide

/-- falsifier theorem: two failing constant-1 rows (`o = [false, false]`) have unweighted characteristic-2
defect sum `1 ⊕ 1 = 0` (so an unweighted check accepts the forgery), while the weighted
zero-check at `τ` distinguishes them (here over `Int`, defect `[1, 1]` has `mle` `1` at `τ = 0`
and nonzero defect on every failing row). -/
def falsifierTwoConstRows : List GateRow := [gateRow (.const true), gateRow (.const true)]

theorem falsifier_two_failing_rows_cancel_unweighted_xor_but_rejected_by_weighted_mle :
    let o : Nat → Bool := fun _ => false
    let x : Nat → Bool := fun _ => false
    let d0 := o 0 != falsifierTwoConstRows[0].rhs (x 0) (x 0)
    let d1 := o 1 != falsifierTwoConstRows[1].rhs (x 1) (x 1)
    d0 = true ∧ d1 = true ∧ (d0 ^^ d1) = false ∧
      mle (fun r => if r < 2 then (1 : Int) else 0) [2] ≠ 0 := by
  decide

/--
info: [IACR-AUDIT PASS] Dsig.Spine.Circuit.circuit_sumcheck_sound_deg | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.Piop.UniPoly.eval, param:G, param:Tsum]
[IACR-AUDIT PASS] Dsig.Spine.Circuit.circuit_sumcheck_deg4_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.Piop.UniPoly.eval, param:G, param:Tsum]
[IACR-AUDIT PASS] Dsig.Spine.Circuit.deg3_verifier_rejects_honest_deg4_round | axioms: [propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  circuit_sumcheck_sound_deg,
  circuit_sumcheck_deg4_sound,
  deg3_verifier_rejects_honest_deg4_round
]

end Dsig.Spine.Circuit
