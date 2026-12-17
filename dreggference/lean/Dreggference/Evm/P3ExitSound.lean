-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3ExitSpec

/-!
# The ExitP ordinary tape computes the ordinary gates' share of the ExitP program

The ExitP counterpart of `P3OrdinarySound`. `P3OrdinaryTape.program exitp` is
the operation list whose bytes `ExitP.json` carries as `ordinaryTape`. Its
two result registers hold, at a transcript's gate point `u` (20 coordinates:
6 bit, 10 row, 4 top), table point `v` (20: 6 bit, 14 word), `gamma` and a
statement, the part of `P3ExitProgram.system basis pub`'s constant and of the
extension of its weights that belongs to the ordinary gates
`ordinaryAt ..< ordinaryAt + 2^10`, the gates whose four top coordinates are
one.

* `exitInputs u v g pub` places the 63 inputs as `progLayout _ _ 984 1144`
  does: zero, one, `u`, `v`, `gamma`, and the 20 statement projections
  `projections pub s` on the bit weights of `u[0:6]`.
* `exitConst`, `exitMatrix` read the ordinary part off the system's gate
  sides (`P3ExitProgram.rowAt`, `constBit`, `linBit`); `exitRoundConst`,
  `exitRoundMatrix` are the round gates' part and `exitMaskMatrix` the masks'.
* `matrixVal_exit`, `constantVal_exit`: the sums the tape's forms evaluate to
  (`matrixForm_eval`, `constantForm_eval`, `projForm_eval`) are `exitMatrix`
  and `exitConst`. The rows are read through `rowAt_ordinary` and
  `row_proj`; the general row lemmas of `P3OrdinarySpec` do the rest.
* `exit_program_ordinary`: the two registers are `exitConst` and
  `exitMatrix`. `exit_close_values`: the constant and the extension of the
  weights `NativePaymentSound.closeAt` uses (the share coordinate lowest in
  the logical point, `mle_dup`) are the round part plus the register, plus
  the masks' part for the weights.

What these theorems are about is `den exitp.inputCount (program exitp).ops`.
`P3OrdinaryEvm.exitp_frame` proves that the compiled EVM interpreter
`progLayout _ (plan exitp) 984 1144` returns the packed words of those two
registers from its first byte, unless the tape has an explicit Keccak-256
collision. Of the round part, `P3ExitExtra.kernel_spec` proves that the
extra kernel's loop and return in `P3ExitRegular.extra` add the kernel's two
forms to the round evaluator's words, from memory holding the kernel inputs
`kernelRegs u v g` where `extra` reads them; that the round evaluator before
it leaves those inputs and its own words, and how the mask part is evaluated,
are not proved.
-/
namespace Dreggference.Evm.P3ExitTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3Linear
open Dreggference.Evm.P3OrdinaryTape Dreggference.Evm.P3ExitGraph
open Dreggference.Evm.P3S03Program (constBit linBit)
open Dreggference.Evm.P3ExitProgram (system rowAt rowAt_fits)

variable {R : Type} [LawfulIntegralDomain R]

/-! ## The ordinary part of the ExitP program -/

/-- The 63 input registers for a gate point `u` (20 coordinates), a table
point `v` (20 coordinates), `gamma` and a statement. -/
def exitInputs (u v : List R) (g : R) (pub : List (BitVec 64)) (n : Nat) : R :=
  if n = 0 then zero
  else if n = 1 then one
  else if n < 22 then u.getD (n - 2) zero
  else if n < 42 then v.getD (n - 22) zero
  else if n = 42 then g
  else total ((List.range 64).map fun b =>
    mul (bitVal ((projections pub (n - 43)).getLsbD b)) (tab (u.take 6) b))

/-- Gate bit `i` belongs to an ordinary gate. -/
def exitBit (i : Nat) : Prop := 64 * ordinaryAt ≤ i

instance (i : Nat) : Decidable (exitBit i) := inferInstanceAs (Decidable (64 * ordinaryAt ≤ i))

/-- The three side constants of gate bit `i`, joined by powers of `g`. -/
def exitC (pub : List (BitVec 64)) (g : R) (i : Nat) : R :=
  add (constBit (rowAt (projections pub) (i / 64)).a (i % 64))
    (mul g (add (constBit (rowAt (projections pub) (i / 64)).b (i % 64))
      (mul g (constBit (rowAt (projections pub) (i / 64)).c (i % 64)))))

/-- The three sides' weights of gate bit `i` on table bit `j`. -/
def exitL (pub : List (BitVec 64)) (g : R) (i j : Nat) : R :=
  add (linBit (rowAt (projections pub) (i / 64)).a (i % 64) (unit j))
    (mul g (add (linBit (rowAt (projections pub) (i / 64)).b (i % 64) (unit j))
      (mul g (linBit (rowAt (projections pub) (i / 64)).c (i % 64) (unit j)))))

/-- The constant of the ordinary gates at a gate point. -/
def exitConst (pub : List (BitVec 64)) (u : List R) (g : R) : R :=
  mle (fun i => if exitBit i then exitC pub g i else zero) u

/-- The weight of table bit `j` in the ordinary gates at a gate point. -/
def exitWeight (pub : List (BitVec 64)) (u : List R) (g : R) (j : Nat) : R :=
  mle (fun i => if exitBit i then exitL pub g i j else zero) u

/-- The matrix reading of the ordinary gates: the extension of their weights
over the 2^20 table bits at `w`. -/
def exitMatrix (pub : List (BitVec 64)) (u : List R) (g : R) (w : List R) : R :=
  mle (exitWeight pub u g) w

/-- `exitConst` for the round gates. -/
def exitRoundConst (pub : List (BitVec 64)) (u : List R) (g : R) : R :=
  mle (fun i => if ¬ exitBit i then exitC pub g i else zero) u

/-- `exitWeight` for the round gates. -/
def exitRoundWeight (pub : List (BitVec 64)) (u : List R) (g : R) (j : Nat) : R :=
  mle (fun i => if ¬ exitBit i then exitL pub g i j else zero) u

/-- `exitMatrix` for the round gates. -/
def exitRoundMatrix (pub : List (BitVec 64)) (u : List R) (g : R) (w : List R) : R :=
  mle (exitRoundWeight pub u g) w

/-- The weight of table bit `j` in the ExitP masks: the three endpoint masks
scaled by `l = u₀² + u₀` and joined by powers of `g`, and `e` times the
rolling blind of the round masks. -/
def exitMaskWeight (basis : Nat → R) (u : List R) (g e : R) (j : Nat) : R :=
  let l := add (mul (u.headD zero) (u.headD zero)) (u.headD zero)
  add (add (mul l (P3ExitProgram.maskField basis 0 (unit j)))
      (mul g (add (mul l (P3ExitProgram.maskField basis 1 (unit j)))
        (mul g (mul l (P3ExitProgram.maskField basis 2 (unit j)))))))
    (mul e (blind (fun i => (P3ExitProgram.roundMask basis i).packet (unit j)) 0 zero u))

/-- The extension of the mask weights over the table bits at `w`. -/
def exitMaskMatrix (basis : Nat → R) (u : List R) (g e : R) (w : List R) : R :=
  mle (exitMaskWeight basis u g e) w

/-! ## The splits -/

/-- **The constant of the ExitP program is the round gates' constant plus the
ordinary gates' constant.** -/
theorem exit_constant_split (basis : Nat → R) (pub : List (BitVec 64)) (u : List R) (g e : R) :
    (system basis pub).program.constant u g e = add (exitRoundConst pub u g) (exitConst pub u g) := by
  unfold exitRoundConst exitConst exitC
  rw [mle_ite_split exitBit, mle_horner]
  rfl

/-- **The extension of the ExitP weights at a table point is the round
gates' matrix plus the ordinary gates' matrix plus the masks' matrix**, at
the point without its share coordinate. -/
theorem exit_weight_split (basis : Nat → R) (pub : List (BitVec 64)) (u : List R) (g e s : R)
    (w : List R) :
    mle (dup ((system basis pub).program.weight u g e)).tab (s :: w) =
      add (add (exitRoundMatrix pub u g w) (exitMatrix pub u g w)) (exitMaskMatrix basis u g e w) := by
  rw [mle_dup]
  unfold exitRoundMatrix exitMatrix exitMaskMatrix
  rw [← mle_add, ← mle_add]
  congr 1
  funext j
  unfold exitRoundWeight exitWeight exitMaskWeight exitL
  rw [mle_ite_split exitBit, mle_horner]
  show add (add (add (mle _ u) _) (mul g (add (add (mle _ u) _) (mul g (add (mle _ u) _))))) _ = _
  rw [regroup_sides, add_assoc]
  rfl

/-! ## The inputs -/

section Inputs
variable (u v : List R) (g : R) (pub : List (BitVec 64))

omit [LawfulIntegralDomain R] in
theorem point_split (hu : u.length = 20) : u = u.take 6 ++ ((u.drop 6).take 10 ++ u.drop 16) := by
  match u, hu with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem uLoV_inputs (hu : u.length = 20) : uLoV exitp (exitInputs u v g pub) = u.take 6 := by
  match u, hu with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem rV_inputs (hu : u.length = 20) : rV exitp (exitInputs u v g pub) = (u.drop 6).take 10 := by
  match u, hu with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem vLoV_inputs (hv : v.length = 20) : vLoV exitp (exitInputs u v g pub) = v.take 6 := by
  match v, hv with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem sV_inputs (hv : v.length = 20) : sV exitp (exitInputs u v g pub) = v.drop 6 := by
  match v, hv with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

/-- ExitP's top coordinates are `u[16:20]`. -/
theorem topVal_inputs (hu : u.length = 20) (x : R) :
    topVal exitp (exitInputs u v g pub) x = (u.drop 16).foldl mul x := by
  match u, hu with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem gamma_inputs : exitInputs u v g pub exitp.gammaNode = g := rfl

/-- Input `43 + s` is projection `s` on the bit weights of `u[0:6]`. -/
theorem proj_inputs (hu : u.length = 20) (s : Nat) :
    exitInputs u v g pub (projAt + s) = wordVal exitp (exitInputs u v g pub) (projections pub s) := by
  rw [wordVal, uLoV_inputs u v g pub hu]
  unfold exitInputs projAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

omit [LawfulIntegralDomain R] in
theorem lengths (hu : u.length = 20) :
    (u.take 6).length = 6 ∧ ((u.drop 6).take 10).length = 10 ∧ (u.drop 16).length = 4 := by
  simp [hu]

end Inputs

/-! ## One row of the ordinary gates -/

/-- Rows past the 724 of `ordinary` are `zeroRow`. -/
theorem rows_tail {i : Nat} (h : 724 ≤ i) : rows.getD i zeroRow = zeroRow := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_rows]; exact h)]
  rfl

theorem ordinary_tail (k : Nat → BitVec 64) {i : Nat} (h : 724 ≤ i) :
    (ordinary k).getD i zeroRow = zeroRow := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_ordinary]; exact h)]
  rfl

/-- The constant of a row with a projection on its c side: the zero
statement's row plus the projection's term. -/
theorem rowConst_withProj (inp : Nat → R) (k : Nat → BitVec 64) (i : Nat) (r : SlabAndRow)
    (s : Option Nat) (hc : ∀ x, s = some x → r.c.constWord = 0#64) :
    rowConst exitp inp i (withProj k r s) =
      add (rowConst exitp inp i r) (s.elim zero fun x => constVal exitp inp (2, k x, i)) := by
  cases s with
  | none => exact (add_zero _).symm
  | some x =>
    show add (constVal exitp inp (0, r.a.constWord, i))
        (add (constVal exitp inp (1, r.b.constWord, i)) (constVal exitp inp (2, k x, i))) =
      add (add (constVal exitp inp (0, r.a.constWord, i))
        (add (constVal exitp inp (1, r.b.constWord, i)) (constVal exitp inp (2, r.c.constWord, i))))
        (constVal exitp inp (2, k x, i))
    rw [hc x rfl, constVal_zero, add_zero, add_assoc]

/-! ## The two readings agree -/

/-- **The matrix sum over `termEntries` is the ordinary gates' matrix
reading.** For every gate point `u`, table point `v`, `gamma` and statement,
in every integral domain of characteristic two, the sum the tape's matrix form
is built from, on the inputs the EVM interpreter places, is the extension of
the ordinary gates' weights in `P3ExitProgram.system`. -/
theorem matrixVal_exit (two : ∀ x : R, add x x = zero) (u v : List R) (g : R)
    (pub : List (BitVec 64)) (hu : u.length = 20) (hv : v.length = 20) :
    matrixVal exitp (exitInputs u v g pub) = exitMatrix pub u g v := by
  obtain ⟨l6, l10, l4⟩ := lengths u hu
  have hV : (v.take 6).length = 6 := by simp [hv]
  have hS : (v.drop 6).length = 14 := by simp [hv]
  have step : ∀ i, mle (fun j => if exitBit i then exitL pub g i j else zero) v =
      if exitBit i then Kw g (v.take 6) (v.drop 6) (rowAt (projections pub) (i / 64)) (i % 64)
      else zero := by
    intro i
    by_cases h : exitBit i
    · simp only [ite_eq_left h]
      have fits := rowAt_fits (projections pub) (i / 64)
      have hb : i % 64 < 64 := Nat.mod_lt _ (by decide)
      conv => lhs; rw [← List.take_append_drop 6 v]
      unfold exitL
      rw [mle_horner, mle_linBit two _ _ hV (fun x hx => by rw [hS]; exact fits.1 x hx) hb,
        mle_linBit two _ _ hV (fun x hx => by rw [hS]; exact fits.2.1 x hx) hb,
        mle_linBit two _ _ hV (fun x hx => by rw [hS]; exact fits.2.2 x hx) hb]
      rfl
    · simp only [ite_eq_right h]
      exact mle_const zero _
  have e1 : exitMatrix pub u g v =
      mle (fun j => mle (fun i => if exitBit i then exitL pub g i j else zero) u) v := rfl
  rw [e1, ← mle_swap (fun i j => if exitBit i then exitL pub g i j else zero) u v]
  rw [show (fun i => mle (fun j => if exitBit i then exitL pub g i j else zero) v) = _ from funext step]
  conv => rhs; rw [point_split u hu]
  rw [mle_gates exitBit ordinaryAt
    (fun hi lo => Kw g (v.take 6) (v.drop 6) (rowAt (projections pub) hi) lo) _ _ _ l6
    (by rw [l10, l4]; rfl) fun i => Iff.rfl, l10]
  have rowk : ∀ k, mul (eqTab ((u.drop 6).take 10) k)
      (mle (Kw g (v.take 6) (v.drop 6) (rowAt (projections pub) (ordinaryAt + k))) (u.take 6)) =
        total ((rowEntries (rows.getD k zeroRow) k).map (entryVal exitp (exitInputs u v g pub))) := by
    intro k
    rw [← rowEntries_withProj (projections pub) _ (projSlots.getD k none), ← row_proj,
      ← rowAt_ordinary, ← row_matrix two exitp_ok (exitInputs u v g pub), rV_inputs u v g pub hu,
      uLoV_inputs u v g pub hu, gamma_inputs, vLoV_inputs u v g pub hv, sV_inputs u v g pub hv,
      tab_eq two]
  rw [sumTo_congr _ (fun k _ => rowk k), show (2 : Nat) ^ 10 = 724 + 300 from rfl,
    sumTo_extend 724 (fun i hi => by rw [rows_tail hi]; rfl)]
  rw [matrixVal, topVal_inputs u v g pub hu, show exitp.entries = termEntries from rfl, termEntries_rows]

/-- **The constant sum over `litEntries` and the projection entries is the
ordinary gates' constant.** For every gate point `u`, `gamma` and statement,
in every integral domain of characteristic two, the sum the tape's constant
form is built from (`constantForm_eval` with `projForm_eval`), on the inputs
the EVM interpreter places, is the extension of the ordinary gates' side
constants in `P3ExitProgram.system`. -/
theorem constantVal_exit (two : ∀ x : R, add x x = zero) (u v : List R) (g : R)
    (pub : List (BitVec 64)) (hu : u.length = 20) :
    constantVal exitp (exitInputs u v g pub) (projForm.eval (tableVal exitp (exitInputs u v g pub))) =
      exitConst pub u g := by
  obtain ⟨l6, l10, l4⟩ := lengths u hu
  have e1 : exitConst pub u g =
      mle (fun i => if exitBit i then KC g (rowAt (projections pub) (i / 64)) (i % 64) else zero) u :=
    rfl
  rw [e1]
  conv => rhs; rw [point_split u hu]
  rw [mle_gates exitBit ordinaryAt (fun hi lo => KC g (rowAt (projections pub) hi) lo) _ _ _ l6
    (by rw [l10, l4]; rfl) fun i => Iff.rfl, l10]
  have rowk : ∀ k, mul (eqTab ((u.drop 6).take 10) k)
      (mle (KC g (rowAt (projections pub) (ordinaryAt + k))) (u.take 6)) =
        rowConst exitp (exitInputs u v g pub) k ((ordinary (projections pub)).getD k zeroRow) := by
    intro k
    rw [← rowAt_ordinary, ← row_const two exitp_ok (exitInputs u v g pub), rV_inputs u v g pub hu,
      uLoV_inputs u v g pub hu, gamma_inputs, tab_eq two]
  rw [sumTo_congr _ (fun k _ => rowk k), show (2 : Nat) ^ 10 = 724 + 300 from rfl,
    sumTo_extend 724 (fun i hi => by rw [ordinary_tail _ hi]; exact rowConst_zero _ _)]
  rw [constantVal, topVal_inputs u v g pub hu, show exitp.constEntries = litEntries from rfl,
    litEntries_rows, projForm_eval two, projEntries_rows, ← sumTo_add]
  refine congrArg (fun x => List.foldl mul x (u.drop 16)) (sumTo_congr _ fun i _ => ?_)
  rw [row_proj, rowConst_withProj _ _ _ _ _ fun x hx => rows_c_zero hx]
  refine congrArg (add _) ?_
  cases projSlots.getD i none with
  | none => rfl
  | some s =>
    show mul _ (mul _ (exitInputs u v g pub (projAt + s))) = mul _ (mul _ _)
    rw [proj_inputs u v g pub hu]

/-! ## The tape -/

theorem inputs_lawful (u v : List R) (g : R) (pub : List (BitVec 64)) :
    Inputs (exitInputs u v g pub) := ⟨rfl, rfl⟩

/-- **The two result registers of the ExitP ordinary tape's program hold the
constant and the matrix reading of the ordinary ExitP gates**, for the gate
point `u`, the table point `v`, `g` and the statement `pub`, with the 63
inputs placed by `exitInputs`. -/
theorem exit_program_ordinary (two : ∀ x : R, add x x = zero) (u v : List R) (g : R)
    (pub : List (BitVec 64)) (hu : u.length = 20) (hv : v.length = 20) :
    den exitp.inputCount (program exitp).ops (exitInputs u v g pub) (program exitp).constant =
        exitConst pub u g ∧
      den exitp.inputCount (program exitp).ops (exitInputs u v g pub) (program exitp).matrix =
        exitMatrix pub u g v := by
  have h := program_den exitp_ok two (exitInputs u v g pub) (inputs_lawful u v g pub)
  exact ⟨by rw [h.1, constantForm_eval two exitp_ok exitp_bounded]; exact constantVal_exit two u v g pub hu,
    by rw [h.2.1, matrixForm_eval two exitp_ok exitp_bounded, matrixVal_exit two u v g pub hu hv]⟩

/-- **The two values the verifier's last check uses, with the ExitP tape's
registers in them.** For the ExitP program of a statement, the constant is
the round gates' constant plus the tape's constant register, and the
extension of the weights at the logical point (share coordinate lowest, then
the 20 table coordinates) is the round gates' matrix, plus the tape's matrix
register, plus the masks' matrix. -/
theorem exit_close_values (two : ∀ x : R, add x x = zero) (basis : Nat → R)
    (u v : List R) (g e s : R) (pub : List (BitVec 64)) (hu : u.length = 20) (hv : v.length = 20) :
    (system basis pub).program.constant u g e =
        add (exitRoundConst pub u g)
          (den exitp.inputCount (program exitp).ops (exitInputs u v g pub) (program exitp).constant) ∧
      mle (dup ((system basis pub).program.weight u g e)).tab (s :: v) =
        add (add (exitRoundMatrix pub u g v)
          (den exitp.inputCount (program exitp).ops (exitInputs u v g pub) (program exitp).matrix))
          (exitMaskMatrix basis u g e v) := by
  obtain ⟨hc, hm⟩ := exit_program_ordinary two u v g pub hu hv
  rw [hc, hm]
  exact ⟨exit_constant_split basis pub u g e, exit_weight_split basis pub u g e s v⟩

end Dreggference.Evm.P3ExitTape

open Dreggference.Evm.P3ExitTape in
#assert_std_axioms exit_constant_split exit_weight_split matrixVal_exit constantVal_exit
  exit_program_ordinary exit_close_values
