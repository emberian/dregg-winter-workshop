import Dsig.Compiler.SlabCallArx

/-!
# `Dsig.Compiler.SlabCallChain` — chained instances of one arx program

A **chain** is `count` instances of one program in which instance `r + 1` reads, as part of its
input, the output instance `r` wrote: a hash chain (Solana's proof of history, `h_{r+1} =
SHA-256(h_r)`), a run of one compression function over a state. As a `SlabCall` family it needs no
new form: the states are consecutive groups of `k` witness words from `base`, instance `r` reads
group `r` (port `(base + j, k)`, stride `k`) between constant ports (`pre`, `post`, stride `0`)
and writes group `r + 1`. Output `r` and input `r + 1` are the same witness words, so the
"strided copy" is the family's strides.

`arx_chain`: in every witness satisfying the block, the low `width` bits of state `r` are the
`r`-th iterate (`Nat.repeat`) of `s ↦ prog.eval (pre ++ s ++ post)` from state `0`. With
`Dsig.Curves.Sha256Arx.prog_eval` the step is `sha256Compress` on the constant words and the
state. A long chain is cut into chunks: chunk `c`'s last state and chunk `c + 1`'s first state
are the same words of one circuit, or public words of two proofs that the receiver (or the fold's
state) compares.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabArx (low)

set_option autoImplicit false

/-- `count` chained instances: state words `base + r * k + j` in, `base + (r + 1) * k + j` out,
the constant words `pre` before the state and `post` after it. -/
def chainFamily (base k count : Nat) (pre post : List Nat) : Family :=
  ⟨count, pre.map (·, 0) ++ (List.range k).map (fun j => (base + j, k)) ++ post.map (·, 0),
    (List.range k).map fun j => (base + k + j, k)⟩

/-- The low `width` bits of state `r`. -/
def chainState (width base k : Nat) (w : Nat → BitVec 64) (r : Nat) : List (BitVec width) :=
  (List.range k).map fun j => low width w (base + r * k + j)

theorem chainFamily_inWords (base k count : Nat) (pre post : List Nat) (r : Nat) :
    (chainFamily base k count pre post).inWords r =
      pre ++ (List.range k).map (fun j => base + r * k + j) ++ post := by
  simp only [chainFamily, Family.inWords, portWord, List.map_append, List.map_map,
    Function.comp_def]
  congr 1
  · congr 1
    · simp
    · exact List.map_congr_left fun j _ => by rw [Nat.mul_comm r k]; omega
  · simp

theorem chainFamily_outWords (base k count : Nat) (pre post : List Nat) (r : Nat) :
    (chainFamily base k count pre post).outWords r =
      (List.range k).map (fun j => base + (r + 1) * k + j) := by
  simp only [chainFamily, Family.outWords, portWord, List.map_map, Function.comp_def]
  exact List.map_congr_left fun j _ => by simp only [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm r k]; omega

/-- **A satisfied chain block iterates its program.** -/
theorem arx_chain (width : Nat) (prog : Arx.Prog width) (base k count : Nat) (pre post : List Nat)
    (w : Nat → BitVec 64)
    (h : CallBlock.Sat ⟨arxCo width prog, [chainFamily base k count pre post]⟩ w) :
    ∀ r, r ≤ count → chainState width base k w r =
      Nat.repeat (fun s => prog.eval (pre.map (low width w) ++ s ++ post.map (low width w))) r
        (chainState width base k w 0) := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hrel := h _ (List.mem_singleton_self _) r (by show r < count; omega)
    rw [chainFamily_inWords, chainFamily_outWords] at hrel
    have hrel' : ((List.range k).map (fun j => base + (r + 1) * k + j)).map (low width w) =
        prog.eval ((pre ++ (List.range k).map (fun j => base + r * k + j) ++ post).map (low width w)) := by
      have e : ∀ l : List Nat, (l.map w).map (·.setWidth width) = l.map (low width w) := fun l => by
        simp [low, List.map_map, Function.comp_def]
      rw [← e, ← e]
      exact hrel
    rw [Nat.repeat, ← ih (by omega)]
    simp only [List.map_append, List.map_map, Function.comp_def] at hrel'
    simp only [chainState]
    exact hrel'

end Dsig.Compiler.SlabCall
