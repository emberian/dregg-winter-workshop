-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlabWords
import SolanaLift.Surface.Examples.Finance14
import SolanaLift.Surface.Examples.Kernels

/-!
# The example programs as circuits

Layouts for the programs that `SolanaLift.Surface.Examples` writes for sBPF, the same source, and for each a call that it
accepts and one that it refuses. Each pair is a theorem about whatever `Program.compileSlab` gives: the run of the
compiler's order satisfies the circuit on the accepted call, any other state after that call has no witness, and the
refused call has none at all. `#guard` says that the compiler gives something; the kernel cannot evaluate the compiler
on words that are not fixed, because the hash of its tables is opaque to it.
-/

namespace SolanaLift.Surface.Circuits
open SolanaLift.Surface Dsig.Compiler

set_option autoImplicit false

def programId : List Cell := List.replicate 4 (.fix 0x2a2a2a2a2a2a2a2a)

/-- A writable account of the program whose data is `n` words of state. Its lamports are an argument. -/
def account (n : Nat) : AccountCells := { writable := true, key := programId, owner := programId, data := List.replicate n .state }

/-- One such account, and `k` words of instruction data. -/
def single (n k : Nat) : Layout := .called [account n] (List.replicate k .arg) programId

/-- `k` accounts with a word each, and a word of instruction data for each. -/
def several (k : Nat) : Layout := .called (List.replicate k (account 1)) (List.replicate k .arg) programId

/-- A program, the rounds of its loops, its layout, and calls to try it on: arguments and state. -/
structure Example where
  name : String
  program : Program
  rounds : Nat
  layout : Layout
  calls : List (List (BitVec 64) × List (BitVec 64))

def lamports : BitVec 64 := 10000000

def mul6Args : List (BitVec 64) := [lamports, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def round61Args : List (BitVec 64) := [lamports, 1, 2, 3, 4, 2, 11]
def payArgs : List (BitVec 64) := [lamports, lamports, lamports, 0, 30, 12]
def claimArgs : List (BitVec 64) := [lamports, 2, 30, 100, 40, 5000, 0, 0, 0, 0, 0]
def zeros (n : Nat) : List (BitVec 64) := List.replicate n 0

def examples : List Example := [
  { name := "surface_mul6", program := Kernels.mul6, rounds := 1, layout := single 6 12
    calls := [(mul6Args, zeros 6), ([lamports, 2013265920, 7, 1, 2, 3, 2013265920, 5, 2013265919, 2013265920, 9, 8, 2013265920], zeros 6)] },
  { name := "surface_round61", program := Kernels.round61, rounds := 1, layout := single 1 6, calls := [(round61Args, zeros 1)] },
  { name := "surface_books", program := Kernels.books, rounds := 1, layout := single 6 2
    calls := [([lamports, 1, 500], [3, 1000, 900, 100, 0, 0]), ([lamports, 2, 500], [3, 1000, 900, 100, 0, 0]),
      ([lamports, 3, 100], [3, 1000, 900, 100, 0, 0]), ([lamports, 4, 60], [3, 1000, 900, 100, 40, 1])] },
  { name := "surface_pay3", program := Kernels.payAll, rounds := 4, layout := several 3, calls := [(payArgs, [100, 5, 0])] },
  { name := "surface_finance14", program := Finance14.finance14Short, rounds := 18, layout := single 6 10
    calls := [(claimArgs, zeros 6),
      ([lamports, 1, 20000000, 30000000, 5000, 1000000, 13000000, 0, 0, 0, 0], zeros 6),
      ([lamports, 3, 1000000000, 2000000000, 0, 0, 1000000, 3000000, 5000, 0, 0], zeros 6),
      ([lamports, 4, 1000000000, 2000000000, 0, 0, 1000000, 3000000, 5000, 0, 0], zeros 6),
      ([lamports, 5, 1000, 2000, 100000, 300000, 50000, 1, 0, 0, 0], zeros 6),
      ([lamports, 6, 500, 100000, 300000, 50000, 1, 1, 0, 0, 0], zeros 6),
      ([lamports, 7, 5000000000, 4000000000, 0, 0, 0, 0, 0, 0, 0], zeros 6),
      ([lamports, 8, 2, 30000000, 100, 10, 50, 1000, 1200, 500, 40000], zeros 6),
      ([lamports, 9, 1000, 100, 7, 50, 12, 1555, 0, 0, 0], zeros 6),
      ([lamports, 10, 1000, 100, 7, 50, 900, 1, 2, 3, 0], zeros 6),
      ([lamports, 11, 890880, 0, 0, 165, 3480, 2, 0, 0, 0], zeros 6),
      ([lamports, 12, 0, 200000, 1000, 65536, 5, 2, 0, 0, 0], zeros 6),
      ([lamports, 13, 1, 2, 3, 4, 5, 600, 7000, 80000, 9], zeros 6),
      ([lamports, 14, 1000, 2000, 3000, 4000, 5000, 0, 0, 0, 0], zeros 6)] }]

section
variable {c : SlabCall.Circuit} {ds : List SlabCall.Def}

/-- An accepted call and a refused one, on a layout with `k` words of state. -/
theorem pair {p : Program} {N : Nat} {L : Layout} {as bad pre post : List (BitVec 64)} {k : Nat} (h : p.compileSlab N L = .ok (c, ds)) (hL : 8 * L.length + 8 ≤ 2 ^ 32)
    (hk : L.states = k) (ha : as.length = L.args) (hb : bad.length = L.args) (hp : pre.length = k) (hq : post.length = k)
    (e : p.evalWords N (L.words as pre) = some (L.words as post)) (r : p.refusesWords N (L.words bad pre) = true) :
    (c.Sat (as ++ pre ++ post) (slabRun c ds (as ++ pre)) ∧ ∀ post', post'.length = k → post' ≠ post → ¬ ∃ w, c.Sat (as ++ pre ++ post') w) ∧
      ∀ post, post.length = k → ¬ ∃ w, c.Sat (bad ++ pre ++ post) w := by
  subst hk
  exact ⟨Program.accepts_words h hL ha hp hq e, Program.refuses_words h hL hb hp r⟩

/-- `X * X^5 = 31`, and nothing else; a limb that is not reduced is refused. -/
theorem mul6_circuit (h : Kernels.mul6.compileSlab 1 (single 6 12) = .ok (c, ds)) :
    (c.Sat (mul6Args ++ zeros 6 ++ [31, 0, 0, 0, 0, 0]) (slabRun c ds (mul6Args ++ zeros 6)) ∧
      ∀ post, post.length = 6 → post ≠ [31, 0, 0, 0, 0, 0] → ¬ ∃ w, c.Sat (mul6Args ++ zeros 6 ++ post) w) ∧
    ∀ post, post.length = 6 → ¬ ∃ w, c.Sat (mul6Args.set 1 2013265921 ++ zeros 6 ++ post) w :=
  pair h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)

/-- `1 + 2 X + 3 X^2 + 4 X^3` sums to 11 over 0 and 1 and is 49 at 2; the claim 12 is refused. -/
theorem round61_circuit (h : Kernels.round61.compileSlab 1 (single 1 6) = .ok (c, ds)) :
    (c.Sat (round61Args ++ zeros 1 ++ [49]) (slabRun c ds (round61Args ++ zeros 1)) ∧
      ∀ post, post.length = 1 → post ≠ [49] → ¬ ∃ w, c.Sat (round61Args ++ zeros 1 ++ post) w) ∧
    ∀ post, post.length = 1 → ¬ ∃ w, c.Sat (round61Args.set 6 12 ++ zeros 1 ++ post) w :=
  pair h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)

/-- The first of three accounts pays 30 and 12 to the others; it cannot pay 90 and 20 out of 100. Two loops over the
accounts, unrolled by the layout. -/
theorem pay3_circuit (h : Kernels.payAll.compileSlab 4 (several 3) = .ok (c, ds)) :
    (c.Sat (payArgs ++ [100, 5, 0] ++ [58, 35, 12]) (slabRun c ds (payArgs ++ [100, 5, 0])) ∧
      ∀ post, post.length = 3 → post ≠ [58, 35, 12] → ¬ ∃ w, c.Sat (payArgs ++ [100, 5, 0] ++ post) w) ∧
    ∀ post, post.length = 3 → ¬ ∃ w, c.Sat ([lamports, lamports, lamports, 0, 90, 20] ++ [100, 5, 0] ++ post) w :=
  pair h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)

/-- A claim of 30 of 100 on 5000 with 40 sold gives 1500 and a refund of 18; a claim of more than all is refused. One
circuit has all fourteen calculations. -/
theorem finance14_circuit (h : Finance14.finance14Short.compileSlab 18 (single 6 10) = .ok (c, ds)) :
    (c.Sat (claimArgs ++ zeros 6 ++ [1, 1500, 18, 0, 0, 0]) (slabRun c ds (claimArgs ++ zeros 6)) ∧
      ∀ post, post.length = 6 → post ≠ [1, 1500, 18, 0, 0, 0] → ¬ ∃ w, c.Sat (claimArgs ++ zeros 6 ++ post) w) ∧
    ∀ post, post.length = 6 → ¬ ∃ w, c.Sat (claimArgs.set 2 101 ++ zeros 6 ++ post) w :=
  pair h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel)
end

#assert_std_axioms mul6_circuit round61_circuit pay3_circuit finance14_circuit

-- the compiler accepts each of them, so the theorems above are about something
#guard examples.all fun e => (e.program.compileSlab e.rounds e.layout).toOption.isSome

end SolanaLift.Surface.Circuits
