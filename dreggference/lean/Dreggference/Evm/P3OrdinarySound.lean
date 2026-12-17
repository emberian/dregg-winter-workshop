-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinaryDag
import Dreggference.Evm.P3OrdinarySums
import Dreggference.Evm.P3OrdinarySpec

/-!
# The ordinary tape computes the ordinary gates' share of the S03 program

`P3OrdinaryTape.program s03` is the list of operations whose bytes
`P3OrdinaryTape.tape s03` the S03 deployment stores. This file joins what the
neighbouring files prove about it:

* `program_den` (`P3OrdinaryDag`): its two result registers hold the values
  of `constantForm` and `matrixForm`;
* `constantForm_s03`, `matrixForm_eval` (`P3OrdinarySums`): those forms are
  the sums `constantVal`, `matrixVal` over the graph's gate sides;
* `constantVal_spec`, `matrixVal_spec` (`P3OrdinarySpec`): at the inputs of
  a transcript point and statement, the sums are `ordConst` and `ordMatrix`,
  read off `P3S03Program.system`;
* `constant_split`, `weight_split` (`P3OrdinarySplit`): the constant and the
  extension of the weights that `NativePaymentSound.closeAt` uses are the
  round gates' part, plus the ordinary part, plus the masks' part.

`program_ordinary` is the first three together and `close_values` adds the
fourth. Both hold in every integral domain of characteristic two, for every
statement and every point, under `P3S03Program.Layout` (the copies fit
before the statement gates; `P3S03Graph.fits` evaluates it on every build).

What these theorems are about is `den s03.inputCount (program s03).ops`, the
value of a register of the operation list. `P3OrdinaryEvm.s03_frame` proves
that the compiled EVM interpreter `P3NativeOrdinary.prog`, with its inputs
placed as `inputs` says, returns the packed words of those two registers from
its first byte, unless the tape has an explicit Keccak-256 collision. How the
round gates' and the masks' parts (`roundConst`, `roundMatrix`, `maskMatrix`)
are evaluated, on the EVM or in Rust, is not proved.
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3S03Program

variable {R : Type} [LawfulIntegralDomain R]

theorem inputs_lawful (u v : List R) (g : R) (pub : List (BitVec 64)) :
    Inputs (inputs u v g pub) := ⟨rfl, rfl⟩

/-- **The two result registers of the ordinary tape's program hold the
constant and the matrix reading of the ordinary S03 gates**, for the gate
point `u`, the table point `v` (share selector last), `g` and the statement
`pub`, with the 92 inputs placed by `inputs`. `Layout` is evaluated by
`P3S03Graph.fits`. -/
theorem program_ordinary (two : ∀ x : R, add x x = zero) (lay : Layout) (u v : List R) (g : R)
    (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23) :
    den s03.inputCount (program s03).ops (inputs u v g pub) (program s03).constant =
        ordConst pub u g ∧
      den s03.inputCount (program s03).ops (inputs u v g pub) (program s03).matrix =
        ordMatrix pub u g (v.take 22) := by
  have h := program_den s03_ok two (inputs u v g pub) (inputs_lawful u v g pub)
  exact ⟨by rw [h.1, constantForm_s03 two _ lay, constantVal_spec two lay u v g pub hu],
    by rw [h.2.1, matrixForm_eval two s03_ok (s03_bounded lay), matrixVal_spec two lay u v g pub hu hv]⟩

/-- **The two values the verifier's last check uses, with the tape's
registers in them.** For the S03 program of a statement, the constant is the
round gates' constant plus the tape's constant register, and the extension
of the weights at the logical point (share selector first) is the round
gates' matrix, plus the tape's matrix register, plus the masks' matrix. -/
theorem close_values (two : ∀ x : R, add x x = zero) (lay : Layout) (basis : Nat → R)
    (u v : List R) (g e : R) (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23) :
    (system basis pub).program.constant u g e =
        add (roundConst pub u g) (den s03.inputCount (program s03).ops (inputs u v g pub)
          (program s03).constant) ∧
      mle (dup ((system basis pub).program.weight u g e)).tab (v.getD 22 zero :: v.take 22) =
        add (add (roundMatrix pub u g (v.take 22))
          (den s03.inputCount (program s03).ops (inputs u v g pub) (program s03).matrix))
          (maskMatrix basis u g e (v.take 22)) := by
  obtain ⟨hc, hm⟩ := program_ordinary two lay u v g pub hu hv
  rw [hc, hm]
  exact ⟨constant_split basis pub u g e, weight_split basis pub u g e _ _⟩

#assert_std_axioms program_ordinary
#assert_std_axioms close_values

end Dreggference.Evm.P3OrdinaryTape
