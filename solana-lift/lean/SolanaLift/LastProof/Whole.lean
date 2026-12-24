-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Values
import SolanaLift.LastProof.Wired
import Dsig.Tactics.StdAxioms

/-!
# `SolanaLift.LastProof.Whole` — the program `verifier` writes, from a run that ends with success to what its checks found

`verifier p cap` is the main program, `mainG`'s steps one after another and then `r0 := 0`, beside the functions the steps call
(`verifier_functions`). `main_facts`: a run of the main program that goes on, in a program whose steps keep their contracts
(`StepOk`) and whose memory the values follow (`Simulates`), leaves what the steps over the values found (`VSt.facts`) true of the
memory the run started from. What those facts are of the proof is `mainG`'s, step by step, over the values.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop

set_option autoImplicit false

/-- What `verifier` makes the main program from: `mainG`'s results and its build. -/
def built (p : Plan) (cap : ByteArray) (marks : Bool) : (List Code × Nat) × Build :=
  (mainG p (circuitName p cap) rootTable.size).run { marks, partsAt := fParts p }

/-- The main program's steps. -/
def mainSteps (p : Plan) (cap : ByteArray) (marks : Bool) : List Step := (built p cap marks).2.steps.toList

/-- What the steps are read in. -/
def envOf (p : Plan) (cap : ByteArray) (marks : Bool) : Env := ⟨p, (built p cap marks).1.2⟩

/-- The main function where the check is in one call. -/
def mainOne (p : Plan) (cap : ByteArray) (marks : Bool) : Code := .seq (.all ((mainSteps p cap marks).map Step.code)) [movi r0 0]

/-- **The program's functions.** -/
theorem verifier_functions (p : Plan) (cap : ByteArray) (marks : Bool) (hc : (built p cap marks).2.cuts.isEmpty = true) :
    (verifier p cap marks).functions =
      [mainOne p cap marks, productF false, addF, subF, dotBaseF, dotExtF fMulAdd, canonF, tableF true fMul fSub, tableF false fMul fSub,
        hornerBaseF, eqPowersF fMul (.ofNat (built p cap marks).1.2), takeF, nextF, challengeF, pathF, roundF 3, roundF 2, wordF, rootPowerF,
        productF true, roundF 6, mergeF, roundF 4] ++ (built p cap marks).1.1 ++ [roundF (p.nch + 1), roundF 5, shiftF] ++
        (built p cap marks).2.parts.toList := by
  unfold mainOne mainSteps
  unfold built at hc ⊢
  dsimp only [verifier]
  generalize (mainG p (circuitName p cap) rootTable.size).run { marks, partsAt := fParts p } = R at hc ⊢
  obtain ⟨⟨qs, ends⟩, b⟩ := R
  simp only at hc ⊢
  rw [if_pos hc]
  simp only [List.drop_zero, Nat.sub_zero, List.take_of_length_le (Nat.le_of_eq (Array.length_toList))]

/-- The field's functions are where the steps call them. -/
theorem verifier_hasField (p : Plan) (cap : ByteArray) (marks : Bool) (hc : (built p cap marks).2.cuts.isEmpty = true) :
    HasField (verifier p cap marks).functions := by
  rw [verifier_functions p cap marks hc]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The values before the first step: nothing known but the transcript's bytes and the pool's word, which the first steps overwrite; the
memory's own bytes are the read-only data and the input. -/
def initV (M : Bytes) : VSt := ⟨fun _ => none, fun _ => none, digestAt M, (get64 M (adr pool)).toNat, True, True⟩

theorem rep_init (M : Bytes) : Rep M M (initV M) :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), rfl, rfl, fun _ _ => rfl⟩

set_option linter.constructorNameAsVariable false in
/-- **A run of the main program that ends where it goes on leaves the facts its checks found true of the memory it started from**,
wherever the steps over the values find known what they read. The premises are the contracts of the steps, that the functions the steps
call are where they call them, and that the memory follows the values. -/
theorem main_facts (p : Plan) (cap : ByteArray)
    (K : ∀ st, st.isPart = false → StepOk (envOf p cap false) (verifier p cap).functions st)
    (hp : ∀ st ∈ mainSteps p cap false, st.Placed (envOf p cap false) (verifier p cap).functions ∧
      ∀ f body, st = .part f body → ∀ b ∈ body, b.isPart = false ∧ b.Placed (envOf p cap false) (verifier p cap).functions)
    (S : ∀ I, Simulates (envOf p cap false) I)
    {D : Nat} (s : St) (n : Nat) (t : St) (h : Exec (verifier p cap).functions D (mainOne p cap false) s n t) (c : Ctx 65 s)
    (hok : (runV (envOf p cap false) s.mem.byte (mainSteps p cap false) (initV s.mem.byte)).ok) :
    (runV (envOf p cap false) s.mem.byte (mainSteps p cap false) (initV s.mem.byte)).facts := by
  unfold mainOne at h
  generalize (verifier p cap).functions = fs at K hp h
  generalize mainSteps p cap false = steps at hp h hok ⊢
  generalize envOf p cap false = E at K hp hok S ⊢
  obtain ⟨u, n1, n2, h1, h2, e⟩ := exec_seq h
  have hd := steps_exec K steps hp s n1 u h1 c
  exact (S s.mem.byte steps s.mem.byte u.mem.byte (initV s.mem.byte) hd (rep_init _) trivial hok).2

#assert_std_axioms SolanaLift.LastProof.verifier_functions SolanaLift.LastProof.verifier_hasField SolanaLift.LastProof.main_facts

end SolanaLift.LastProof
