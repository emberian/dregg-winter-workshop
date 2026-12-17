import SolanaLift.Compile.BushelSound
import PanZk.Bushel.ClassCell

/-!
# A class of the kit as a Solana program

`Kit.Class.cellFun_step`: for every class of the cell kit, the `LcnfFun` that `cellFun` writes
for its program, run on a memory holding the words of a call and the cells of a state, leaves
the class's state after its step and the step's results in the cells and then makes the checks
after an accepted call, or aborts with `rejectCode` when the class's step refuses the call. It is `cellFun_run` with the class's own
equations: `Kit.Class.env_eq` (the environment a call starts from), `Kit.Class.run` (the program
computes the step) and `Kit.Class.cells_eq` (the cells of a result).
-/

namespace PanZk.Bushel.Kit.Class

open PanZk.Bushel PanZk.Pancake
open SolanaLift.Compile.Bushel
open Trjitt.Lcnf Trjitt.Sbpf

set_option autoImplicit false

/-- **A class's program, compiled to an `LcnfFun`, computes the class's step.** With the call's
    words and the state's cells (then any words, here `tail`, in the remaining result cells) at
    their slot addresses, the function aborts with the code of the first failing check of
    `pre`; otherwise, when `cl.stepOf c s = some r`, it reaches a memory with
    `cl.cells (cl.after r) ++ cl.results r` in the cells and there aborts with the code of the
    first failing check of `post` or returns `0`, and when the step is `none` it aborts with
    `rejectCode`.

    `hargs`: every class's `words` is a list of `K.sg.nargs` words, proved by `rfl` at the class
    (`Kit.Class` states the length only for `words (ofWords g)`, by `words_of`). The other
    hypotheses are those of `cellFun_run`, discharged the same way: `hn`, `hfit`, `hprefit`,
    `hpostfit` from the layout; `fr`, `hR`, `hpre`, `hpost`, `htail` and `hmem` from the memory
    the runtime builds for the call. -/
theorem cellFun_step {C S R Y : Type} (cl : Class C S R Y) (L : Layout) (pre post : List Pre)
    (n : Nat) (hn : cl.K.sg.nargs + cl.K.sg.ncells + 1 + cl.prog.need ≤ n)
    (hfit : L.fits cl.K.sg n) (hprefit : ∀ q ∈ pre, q.fits L) (hpostfit : ∀ q ∈ post, q.fits L)
    (inp : UInt64) (Rm : GuestMem → Prop) (fr : Frame cl.K.sg L inp n Rm)
    (mem : GuestMem) (hR : Rm mem) (hpre : ∀ q ∈ pre, q.mapped mem inp)
    (hpost : ∀ mem', Rm mem' → ∀ q ∈ post, q.mapped mem' inp)
    (c : C) (s : S) (tail : List Word) (hargs : (cl.words c).length = cl.K.sg.nargs)
    (htail : tail.length = cl.K.sg.ncells - cl.k)
    (hmem : ∀ i a, i < cl.K.sg.nargs + cl.K.sg.ncells → slotAddr cl.K.sg L inp i = some a →
      mem.load .b8 a = some (UInt64.ofBitVec ((cl.words c ++ (cl.cells s ++ tail)).getD i 0)))
    (fuel : Nat) (hfuel : cellFuel cl.K.sg pre post cl.k cl.prog ≤ fuel) :
    match preFail mem inp pre with
    | some code => evalLcnfFun fuel (cellFun cl.K.sg L pre post cl.k cl.prog) [inp] mem =
        .abort code mem
    | none =>
      match cl.stepOf c s with
      | some r => ∃ mem', Rm mem' ∧
          (∀ j a, j < cl.K.sg.ncells → slotAddr cl.K.sg L inp (cl.K.sg.nargs + j) = some a →
            mem'.load .b8 a =
              some (UInt64.ofBitVec ((cl.cells (cl.after r) ++ cl.results r).getD j 0))) ∧
          evalLcnfFun fuel (cellFun cl.K.sg L pre post cl.k cl.prog) [inp] mem =
            match preFail mem' inp post with
            | some code => .abort code mem'
            | none => .ok 0 mem'
      | none => ∃ mem', Rm mem' ∧
          evalLcnfFun fuel (cellFun cl.K.sg L pre post cl.k cl.prog) [inp] mem =
            .abort rejectCode mem' := by
  have hlen := cl.cells_len s
  have hk := cl.k_le
  have h := cellFun_run cl.K.sg L pre post cl.k cl.prog cl.ok cl.k_le n hn hfit hprefit hpostfit
    inp Rm fr mem hR hpre hpost (cl.words c) (cl.cells s ++ tail) hargs
    (by rw [List.length_append, hlen, htail]; omega) hmem fuel hfuel
  have htake : (cl.cells s ++ tail).take cl.k = cl.cells s := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have henv : opEnv (cl.words c) ((cl.cells s ++ tail).take cl.k ++
      List.replicate (cl.K.sg.ncells - cl.k) 0) = cl.K.env c s := by
    rw [htake, cl.env_eq]
    rfl
  have hrun : (cl.prog.run cl.K.sg (cl.K.env c s)).1 = (cl.stepOf c s).map cl.K.cells :=
    cl.run c s
  rw [henv, hrun] at h
  rcases hpf : preFail mem inp pre with _ | code
  · rw [hpf] at h
    rcases hst : cl.stepOf c s with _ | r
    · rw [hst] at h; exact h
    · rw [hst] at h
      obtain ⟨mem', hR', hcl, hev⟩ := h
      exact ⟨mem', hR', fun j a hj ha => by rw [← cl.cells_eq r]; exact hcl j a hj ha, hev⟩
  · rw [hpf] at h; exact h

end PanZk.Bushel.Kit.Class
