import Dsig.Infer.IntProg
import Dsig.Tactics.StdAxioms

/-! # `Dsig.Infer.Dispute`: a wrong trace has an instruction that alone shows it

A proof of a token is hundreds of kilobytes and no Solana instruction checks it. What an
instruction can check is one instruction of the program. A worker commits to the whole
register trace `t` of a step (a Merkle root over its registers, beside the model's root over
its instructions); a challenger who recomputes the step and disagrees bisects with the worker
over instruction indices to one instruction `k`, and the program recomputes that instruction
alone from the opened registers it reads (`Prog.HoldsAt`): the registers before it, the inputs it
reads, the registers it defines.

* `trace_of_holds`: a trace of the right length on which every instruction holds **is** the run
  `Prog.regs`. So when a committed trace is not the run, some instruction `k` fails
  `HoldsAt` (`fails_somewhere`), and that one instruction is the evidence a dispute settles on.
* `Instr.exec_size`: an instruction defines exactly `width` registers, so the register indices
  of instruction `k` (`Prog.base`) are fixed by the program, not by the trace.

Who discharges what: the Merkle openings bind the opened registers to the committed root (the
on-chain program's hash checks); the bisection protocol and its timeouts are the program's;
the statement here is that the per-instruction check is complete for the run.
-/
namespace Dsig.Infer

set_option autoImplicit false

theorem Instr.exec_size (tabs : Array (Array Int)) (ins : Array Int) (cur : Nat) (reg : Array Int)
    (i : Instr) : (i.exec tabs ins cur reg).size = reg.size + i.width := by
  cases i with
  | matvec r c m srcs =>
    simp only [Instr.exec, Instr.width]
    split
    · subst_vars
      simp
    · simp
  | _ => simp [Instr.exec, Instr.width]

/-- Registers the first `k` instructions define. -/
def Prog.base (p : Prog) (k : Nat) : Nat := ((p.code.toList.take k).map Instr.width).sum

/-- Inputs the first `k` instructions read. -/
def Prog.read (p : Prog) (k : Nat) : Nat := ((p.code.toList.take k).filter Instr.isInput).length

/-- **The one-instruction check.** Instruction `k`, run on the registers of `t` before it and
the inputs it has read, defines the registers of `t` up to instruction `k + 1`. -/
def Prog.HoldsAt (p : Prog) (ins : List Int) (t : Array Int) (k : Nat) : Prop :=
  ∀ i, p.code.toList[k]? = some i →
    (runStep p.tables ins.toArray (t.extract 0 (p.base k), p.read k) i).1 = t.extract 0 (p.base (k + 1))

theorem take_succ_of_getElem? {α : Type} (l : List α) (k : Nat) (x : α) (h : l[k]? = some x) :
    l.take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, h]
  rfl

/-- The run of the first `k` instructions is the prefix of `t` when every instruction before
`k` holds. -/
theorem prefix_of_holds (p : Prog) (ins : List Int) (t : Array Int)
    (h : ∀ k < p.code.size, p.HoldsAt ins t k) :
    ∀ k, k ≤ p.code.size →
      (p.code.toList.take k).foldl (runStep p.tables ins.toArray) (Array.mkEmpty p.code.size, 0) =
        (t.extract 0 (p.base k), p.read k)
  | 0, _ => by
    simp [Prog.base, Prog.read, Array.mkEmpty]
  | k + 1, hk => by
    have hlt : k < p.code.toList.length := by simp; omega
    obtain ⟨i, hi⟩ : ∃ i, p.code.toList[k]? = some i := ⟨_, List.getElem?_eq_getElem hlt⟩
    have ih := prefix_of_holds p ins t h k (by omega)
    have e := take_succ_of_getElem? _ _ _ hi
    rw [e, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    apply Prod.ext
    · exact h k (by omega) i hi
    · simp only [runStep, Prog.read, e, List.filter_append, List.length_append]
      cases hin : i.isInput <;> simp [List.filter, hin]

/-- **A trace on which every instruction holds is the run.** -/
theorem trace_of_holds (p : Prog) (ins : List Int) (t : Array Int)
    (hs : t.size = p.base p.code.size) (h : ∀ k < p.code.size, p.HoldsAt ins t k) :
    t = p.regs ins := by
  have e := prefix_of_holds p ins t h p.code.size (Nat.le_refl _)
  have hall : p.code.toList.take p.code.size = p.code.toList := by
    apply List.take_of_length_le
    simp
  rw [hall, Array.foldl_toList] at e
  unfold Prog.regs
  rw [e]
  simp only
  rw [← hs]
  exact Array.extract_size.symm

/-- **A committed trace that is not the run has an instruction that fails alone.** -/
theorem fails_somewhere (p : Prog) (ins : List Int) (t : Array Int)
    (hs : t.size = p.base p.code.size) (hne : t ≠ p.regs ins) :
    ∃ k < p.code.size, ¬ p.HoldsAt ins t k := by
  apply Classical.byContradiction
  intro hno
  apply hne
  apply trace_of_holds p ins t hs
  intro k hk
  apply Classical.byContradiction
  intro hk'
  exact hno ⟨k, hk, hk'⟩

#assert_std_axioms trace_of_holds
#assert_std_axioms fails_somewhere

end Dsig.Infer
