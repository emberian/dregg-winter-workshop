-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3OrdinaryFront
import Dreggference.Evm.P3OrdinarySound
import Dreggference.Evm.P3ExitSound

/-!
# The deployed ordinary interpreter returns the ordinary gates' share

`P3NativeOrdinary.progLayout addr (plan S) sb fb` is the contract the verifier calls for the
ordinary gates of relation `S`. For S03 (`progLayout _ _ 1104 1456`) and ExitP
(`progLayout _ _ 984 1144`), `s03_returns` and `exitp_returns` state what it returns once the tape
is in memory: from any state whose bytes from `0x30000` on hold `tape S`, with the call data laid
out as `Calldata` (the transcript's points and `gamma` as field elements, then the statement words),
the rest of the program after the fetch either halts exceptionally or returns the two packed words
of the ordinary gates' constant and matrix reading (`P3OrdinarySound.program_ordinary`,
`P3ExitTape.exit_program_ordinary`).

`progLayout_refines` carries `EvmProg.eval` of `progLayout` to the Jaune semantics of its compiled
bytes; composed with these theorems, a frame running those bytes that reaches the point after the
fetch with the tape in memory returns those words or halts exceptionally. The fetch itself (the
`STATICCALL` to the book contract, the length and digest checks) is not covered here.

Each theorem's hypotheses: `tight S = true` and `Layout`, evaluated on every build
(`#assert_pinned_tape` in `P3GraphPins`, `P3S03Graph`/`P3ExitGraph.fits`); the lengths of the points;
the call-data layout and the tape in memory, which are the caller's.
-/

namespace Dreggference.Evm.P3OrdinaryEvm
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3OrdinaryProg
open Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3OrdinaryFront
open Dreggference.Evm.P3OrdinaryPublic (Le8)
open Dreggference.Evm.P3WideRead (Limbs)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_add rep_inj)
open Dreggference.Evm.P3WideTimes (word)
open Dreggference.Evm.Tactics (EvmHoare)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
set_option autoImplicit false

/-- `tight`, which the build evaluates, includes `fits`. -/
theorem fits_of_tight {S : Shape} (h : tight S = true) :
    fitsOf S.inputCount (pubStart S) (program S) = true := by
  unfold tight at h
  unfold program
  generalize (compile S).run {} = r at h ⊢
  obtain ⟨⟨bits, c, m⟩, dag⟩ := r
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem two (x : F) : add x x = zero := rep_inj (by rw [rep_add, Nat.xor_self, rep_zero])

/-- **The call data of the ordinary interpreter**: the field elements `xs` from byte 0, 24 bytes
each as three little-endian limbs, then the statement words `ws`, eight little-endian bytes each. -/
def Calldata (cd : Bytes) (xs : List F) (ws : List (BitVec 64)) : Prop :=
  (∀ i, i < xs.length → Limbs cd (24 * i) (xs.getD i zero)) ∧
    ∀ i, i < ws.length → Le8 cd (24 * xs.length + 8 * i) (ws.getD i 0#64).toNat

/-- The statement projection of a shape: `wordVal` of a statement word is the sum the interpreter
forms from the bit-weight registers. -/
theorem proj_den {S : Shape} (hS : S.Ok) (inp : Nat → F) (hi : Inputs inp) (c : BitVec 64) :
    total ((List.range 64).map fun b => mul (bitVal (c.getLsbD b)) (tab ((S.uNodes.take 6).map inp) b)) =
      total ((List.range 64).map fun b =>
        mul (bitVal (c.toNat.testBit b)) (den S.inputCount (program S).ops inp (bitReg (program S) b))) := by
  have h := (program_den hS two inp hi).2.2
  refine total_map_congr fun b hb => ?_
  rw [List.mem_range] at hb
  congr 1
  unfold bitReg
  split
  · rw [(h b (by omega)).1]
  · rw [(h (b - 32) (by omega)).2, show 32 + (b - 32) = b by omega]

section S03
variable {ctx : CallContext} {w : World}

theorem inputs_scalar (u v : List F) (g : F) (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23)
    (i : Nat) (hi : i < 46) : inputs u v g pub (2 + i) = (u ++ v ++ [g]).getD i zero := by
  unfold inputs
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : 2 + i < 24
  · rw [if_pos h1, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega),
      show 2 + i - 2 = i by omega]
  · rw [if_neg h1]
    by_cases h2 : 2 + i < 47
    · rw [if_pos h2, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), hu,
        show 2 + i - 24 = i - 22 by omega]
    · rw [if_neg h2, if_pos (by omega), List.getElem?_append_right (by simp; omega)]
      simp [hu, hv, show i = 45 by omega]

/-- **S03.** After the fetch, `progLayout _ (plan s03) 1104 1456` returns, or halts exceptionally,
the packed words of the ordinary S03 gates' constant `ordConst pub u g` and matrix reading
`ordMatrix pub u g (v.take 22)`, for the gate point `u`, the table point `v`, `gamma` and the 44
statement words in the call data. -/
theorem s03_returns (ht : tight s03 = true) (lay : P3S03Program.Layout) (u v : List F) (g : F)
    (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23) (hpub : pub.length = 44)
    (T : Nat → UInt8) (htape : P3OrdinaryProg.Holds T 0x30000 (bs (tape s03))) (hcd : Calldata ctx.calldata (u ++ v ++ [g]) pub)
    (addr : Nat) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (fun s => ∃ F, Line w F [] s ∧ Above T F) (fun _ => False)
      (Returns (word (rep (ordConst pub u g)) ++ word (rep (ordMatrix pub u g (v.take 22)))))
      (rest 3 (P3NativeOrdinary.progLayout addr (plan s03) 1104 1456).main) := by
  obtain ⟨hc, hm⟩ := program_ordinary two lay u v g pub hu hv
  rw [← hc, ← hm]
  have hlen : (u ++ v ++ [g]).length = 46 := by simp [hu, hv]
  have hi : Inputs (inputs u v g pub) := inputs_lawful u v g pub
  have hf := fits_of_tight ht
  rw [show s03.inputCount = 92 from rfl, show pubStart s03 = 48 from rfl] at hf
  have wf : WF (program s03) 92 48 := ⟨program_reads s03_ok, hf⟩
  have ht' : P3OrdinaryProg.Holds T 0x30000 (bs (encode (program s03))) := htape
  have hl : ∀ i, i < 1104 / 24 → Limbs ctx.calldata (24 * i) (inputs u v g pub (2 + i)) := fun i hi' => by
    rw [inputs_scalar u v g pub hu hv i hi']; exact hcd.1 i (by rw [hlen]; exact hi')
  have hcd' : ∀ i, i < 44 → Le8 ctx.calldata (1104 + 8 * i) ((pub.getD i 0#64).toNat) := fun i hi' => by
    have := hcd.2 i (by rw [hpub]; exact hi'); rwa [hlen] at this
  have hproj : ∀ i, i < 44 → inputs u v g pub (2 + 1104 / 24 + i) = total ((List.range 64).map fun b =>
      mul (bitVal (((pub.getD i 0#64).toNat).testBit b)) (den 92 (program s03).ops (inputs u v g pub)
        (bitReg (program s03) b))) := fun i hi' => by
    have pd := proj_den s03_ok _ hi (pub.getD i 0#64)
    rw [show s03.inputCount = 92 from rfl] at pd
    rw [← pd]
    unfold inputs
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show 2 + 1104 / 24 + i - 48 = i from by omega, ← uLoV_inputs u v g pub hu]
    rfl
  have h := after_fetch (program s03) 92 (inputs u v g pub) T 1104 44 (fun i => (pub.getD i 0#64).toNat) addr
    wf rfl ht' (by decide) rfl rfl hl hcd' hproj (by decide) (ctx := ctx) (w := w)
  rw [show plan s03 = planOf 92 (program s03) from rfl]
  exact h

#assert_std_axioms s03_returns

end S03

section ExitP
open Dreggference.Evm.P3ExitTape (exitp exitp_ok exitInputs exitConst exitMatrix exit_program_ordinary)
open Dreggference.Evm.P3ExitGraph (projections)
variable {ctx : CallContext} {w : World}

theorem exit_scalar (u v : List F) (g : F) (pub : List (BitVec 64)) (hu : u.length = 20) (hv : v.length = 20)
    (i : Nat) (hi : i < 41) : exitInputs u v g pub (2 + i) = (u ++ v ++ [g]).getD i zero := by
  unfold exitInputs
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : 2 + i < 22
  · rw [if_pos h1, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega),
      show 2 + i - 2 = i by omega]
  · rw [if_neg h1]
    by_cases h2 : 2 + i < 42
    · rw [if_pos h2, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), hu,
        show 2 + i - 22 = i - 20 by omega]
    · rw [if_neg h2, if_pos (by omega), List.getElem?_append_right (by simp; omega)]
      simp [hu, hv, show i = 40 by omega]

/-- The 20 statement projections, the words the ExitP call data carries. -/
def exitWords (pub : List (BitVec 64)) : List (BitVec 64) := (List.range 20).map (projections pub)

/-- **ExitP.** After the fetch, `progLayout _ (plan exitp) 984 1144` returns, or halts
exceptionally, the packed words of the ordinary ExitP gates' constant `exitConst pub u g` and matrix
reading `exitMatrix pub u g v`, for the gate point `u`, the table point `v`, `gamma` and the 20
statement projections `exitWords pub` in the call data. -/
theorem exitp_returns (ht : tight exitp = true) (lay : P3ExitProgram.Layout) (u v : List F) (g : F)
    (pub : List (BitVec 64)) (hu : u.length = 20) (hv : v.length = 20)
    (T : Nat → UInt8) (htape : P3OrdinaryProg.Holds T 0x30000 (bs (tape exitp)))
    (hcd : Calldata ctx.calldata (u ++ v ++ [g]) (exitWords pub)) (addr : Nat) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (fun s => ∃ F, Line w F [] s ∧ Above T F) (fun _ => False)
      (Returns (word (rep (exitConst pub u g)) ++ word (rep (exitMatrix pub u g v))))
      (rest 3 (P3NativeOrdinary.progLayout addr (plan exitp) 984 1144).main) := by
  obtain ⟨hc, hm⟩ := exit_program_ordinary two lay u v g pub hu hv
  rw [← hc, ← hm]
  have hlen : (u ++ v ++ [g]).length = 41 := by simp [hu, hv]
  have hi : Inputs (exitInputs u v g pub) := P3ExitTape.inputs_lawful u v g pub
  have hf := fits_of_tight ht
  rw [show exitp.inputCount = 63 from rfl, show pubStart exitp = 43 from rfl] at hf
  have wf : WF (program exitp) 63 43 := ⟨program_reads exitp_ok, hf⟩
  have ht' : P3OrdinaryProg.Holds T 0x30000 (bs (encode (program exitp))) := htape
  have hl : ∀ i, i < 984 / 24 → Limbs ctx.calldata (24 * i) (exitInputs u v g pub (2 + i)) := fun i hi' => by
    rw [exit_scalar u v g pub hu hv i hi']; exact hcd.1 i (by rw [hlen]; exact hi')
  have hcd' : ∀ i, i < 20 → Le8 ctx.calldata (984 + 8 * i) (((exitWords pub).getD i 0#64).toNat) :=
    fun i hi' => by
      have := hcd.2 i (by simp [exitWords]; exact hi'); rwa [hlen] at this
  have hproj : ∀ i, i < 20 → exitInputs u v g pub (2 + 984 / 24 + i) = total ((List.range 64).map fun b =>
      mul (bitVal ((((exitWords pub).getD i 0#64).toNat).testBit b)) (den 63 (program exitp).ops
        (exitInputs u v g pub) (bitReg (program exitp) b))) := fun i hi' => by
    have pd := proj_den exitp_ok _ hi ((exitWords pub).getD i 0#64)
    rw [show exitp.inputCount = 63 from rfl] at pd
    rw [← pd]
    have hw : (exitWords pub).getD i 0#64 = projections pub i := by
      simp only [exitWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
        Option.map_some, Option.getD_some]
    unfold exitInputs
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show 2 + 984 / 24 + i - 43 = i from by omega, ← P3ExitTape.uLoV_inputs u v g pub hu, hw]
    rfl
  have h := after_fetch (program exitp) 63 (exitInputs u v g pub) T 984 20
    (fun i => ((exitWords pub).getD i 0#64).toNat) addr wf rfl ht' (by decide) rfl rfl hl hcd' hproj (by decide)
    (ctx := ctx) (w := w)
  rw [show plan exitp = planOf 63 (program exitp) from rfl]
  exact h

#assert_std_axioms exitp_returns

end ExitP

end Dreggference.Evm.P3OrdinaryEvm
