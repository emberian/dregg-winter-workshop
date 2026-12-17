-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinaryPublic
import Dreggference.Evm.P3OrdinaryTables

/-!
# From the inputs to the runs of the ordinary tape

`P3NativeOrdinary.progLayout` runs, before the tape's runs, the prefix (`bitWeights`), the two
halves of the nibble tables (`buildPart`) and the statement projection (`publicWords`).
`mid_spec` composes `prefix_spec`, `buildPart_spec` twice and `public_spec` with `projV_sel`:
from registers below `q = 2 + sb / 24` holding the inputs, it reaches `Pub`, every register
below `n0 + cut` holding its `den` value, for inputs `inp` whose projection registers
`q + i` hold the sum, over the bits `b` set in statement word `i`, of the bit weight registers
`bitReg p b`.
-/

namespace Dreggference.Evm.P3OrdinaryFront
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3OrdinaryProg
open Dreggference.Evm.P3OrdinaryPrefix (PreAt prefix_spec)
open Dreggference.Evm.P3OrdinaryNibble (Base buildPart_spec sel base ws)
open Dreggference.Evm.P3OrdinaryPublic
open Dreggference.Evm.P3OrdinaryTape (den regBase Program total total_range_succ)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_add)
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
set_option autoImplicit false

/-! ## Packed sums -/

theorem rep_zero : rep (zero : F) = 0 := by decide

theorem rep_one : rep (one : F) = 1 := by decide

theorem sel_fun {ws ws' : Nat → Nat} : ∀ (n : Nat), (∀ k, k < n → ws k = ws' k) → ∀ e, sel ws n e = sel ws' n e
  | 0, _, _ => rfl
  | n + 1, h, e => by
    show sel ws n e ^^^ _ = sel ws' n e ^^^ _
    rw [sel_fun n (fun k hk => h k (by omega)) e, h n (by omega)]

/-- `sel` of packed words is the packed sum of the selected elements. -/
theorem sel_rep (d : Nat → F) (x : Nat) : ∀ n,
    sel (fun b => rep (d b)) n x =
      rep (total ((List.range n).map fun b => mul (bitVal (x.testBit b)) (d b)))
  | 0 => rep_zero.symm
  | n + 1 => by
    rw [total_range_succ, rep_add, ← sel_rep d x n]
    show sel _ n x ^^^ _ = _
    congr 1
    cases x.testBit n
    · simp only [bitVal, Bool.false_eq_true, ↓reduceIte, zero_mul, rep_zero]
    · simp only [bitVal, ↓reduceIte, LawfulCommRing.one_mul]

theorem den_input (n0 : Nat) (ops : Array (Bool × Nat × Nat)) (inp : Nat → F) {r : Nat} (h : r < n0) :
    den n0 ops inp r = inp r := by
  rw [den, if_pos h]

/-! ## The composition -/

/-- The register holding bit weight `b < 64`. -/
def bitReg (p : Program) (b : Nat) : Nat := if b < 32 then p.bits0 + b else p.bits1 + (b - 32)

section Mid
variable (p : Program) (n0 : Nat) (inp : Nat → F) (T : Nat → UInt8) (sb words : Nat) (xs : Nat → Nat)
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem reg_lt {r : Nat} (hr : r < 379) : regAt r + 32 ≤ 0x5000 := by unfold regAt regBase; omega

/-- **The front of the interpreter, after the inputs**: the prefix, both table halves and the
statement projection take registers below `q` holding the inputs to `Pub`. `wf` is
`P3OrdinaryDag.program_reads` and the build's `fitsOf`; `hb1` too is a `fitsOf` conjunct; `hcd`
is the call-data layout and `hproj` the meaning of the projection inputs, both discharged by
the caller's choice of `inp`. -/
theorem mid_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (wf : WF p n0 (2 + sb / 24)) (hn : n0 = 2 + sb / 24 + words) (hb1 : n0 ≤ p.bits1)
    (htape : Holds T 0x30000 (bs (P3OrdinaryTape.encode p)))
    (hcd : ∀ i, i < words → Le8 ctx.calldata (sb + 8 * i) (xs i))
    (hproj : ∀ i, i < words → inp (2 + sb / 24 + i) =
      total ((List.range 64).map fun b => mul (bitVal ((xs i).testBit b)) (den n0 p.ops inp (bitReg p b))))
    (hfb : sb + 8 * words < 2 ^ 256) :
    EvmHoare fns ctx rank hidden
      (fun s => ∃ F, Line w F [] s ∧ Above T F ∧ ∀ r, r < 2 + sb / 24 → val F (regAt r) = rep (inp r))
      (fun s => ∃ F, Line w F [] s ∧ Pub p n0 inp T F) R
      (.seq (P3NativeOrdinary.bitWeights n0 (4 * p.cut)) (.seq (P3NativeOrdinary.buildPart p.bits0 0)
        (.seq (P3NativeOrdinary.buildPart p.bits1 1) (P3NativeOrdinary.publicWords sb (sb + 8 * words))))) := by
  obtain ⟨⟨hpre, hroom, hcut, hsz⟩, ⟨h0, hb0, hb1'⟩, _⟩ := wf.all
  refine hoare_seq (prefix_spec p n0 (2 + sb / 24) inp T hR hE hfn hrank wf htape) ?_
  refine hoare_ex fun F1 => ?_
  intro s ⟨hs, pre⟩
  refine (hoare_seq (buildPart_spec F1 p.bits0 0 hR hE (by decide) (by omega)) ?_) s hs
  refine hoare_ex fun F2 => ?_
  intro s ⟨hs, b2⟩
  refine (hoare_seq (buildPart_spec F2 p.bits1 1 hR hE (by decide) (by omega)) ?_) s hs
  refine hoare_ex fun F3 => ?_
  intro s ⟨hs, b3⟩
  refine Tactics.hoare_weaken (fun _ h => h) (fun t ⟨F4, ht, hp⟩ => ⟨F4, ht, ?_⟩) (fun _ h => h)
    (public_spec F3 sb words hR hE (by omega) hfb) s hs
  have e0 : base 0 = 0x5000 := rfl
  have e1 : base 1 = 0x6000 := rfl
  -- bytes below the tables and from 0x7000 on are those after the prefix
  have f31 : ∀ k, 0x4e0 ≤ k → (k < 0x5000 ∨ 0x7000 ≤ k) → F3 k = F1 k := fun k h1 h2 => by
    rw [b3.frame k h1 (by rw [e1]; omega), b2.frame k h1 (by rw [e0]; omega)]
  have rq : regAt (2 + sb / 24 + words) ≤ 0x5000 := by have := reg_lt (r := n0) (by omega); subst hn; omega
  have bit (b : Nat) (hb : b < 64) : val F1 (regAt (bitReg p b)) = rep (den n0 p.ops inp (bitReg p b)) := by
    unfold bitReg; split
    · exact pre.regs _ (by omega) (by omega)
    · exact pre.regs _ (by omega) (by omega)
  have tabs : Tables F3 (fun b => rep (den n0 p.ops inp (bitReg p b))) := by
    intro j e hj he
    by_cases h8 : j < 8
    · have := b2.done j h8 e he
      rw [e0] at this
      rw [val_congr (G := F3) (F := F2) fun k k1 k2 => b3.frame k (by omega) (by rw [e1]; omega), this]
      refine sel_fun 4 (fun k hk => ?_) e
      show ws F1 p.bits0 j k = rep (den n0 p.ops inp (bitReg p (4 * j + k)))
      rw [← bit (4 * j + k) (by omega)]
      unfold bitReg ws; rw [if_pos (by omega), Nat.add_assoc]
    · have := b3.done (j - 8) (by omega) e he
      rw [e1, show 0x6000 + 512 * (j - 8) + 32 * e = 0x5000 + 512 * j + 32 * e by omega] at this
      rw [this]
      refine sel_fun 4 (fun k hk => ?_) e
      show ws F2 p.bits1 (j - 8) k = rep (den n0 p.ops inp (bitReg p (4 * j + k)))
      rw [← bit (4 * j + k) (by omega)]
      unfold bitReg ws; rw [if_neg (by omega)]
      have rr := reg_lt (r := p.bits1 + 4 * (j - 8) + k) (by omega)
      have := regAt_ge (p.bits1 + 4 * (j - 8) + k)
      rw [val_congr (G := F2) (F := F1) fun k' k1 k2 => b2.frame k' (by omega) (by rw [e0]; omega)]
      congr 2; omega
  refine ⟨fun k hk => ?_, fun r hr => ?_⟩
  · rw [hp.frame k (by omega) (by omega), f31 k (by omega) (by omega)]; exact pre.tape k hk
  · by_cases hq : 2 + sb / 24 ≤ r ∧ r < n0
    · have hi : r - (2 + sb / 24) < words := by omega
      have := hp.done _ hi
      rw [show 2 + sb / 24 + (r - (2 + sb / 24)) = r by omega] at this
      rw [this, projV_sel tabs (hcd _ hi), sel_rep (fun b => den n0 p.ops inp (bitReg p b)), ← hproj _ hi,
        show 2 + sb / 24 + (r - (2 + sb / 24)) = r by omega, den_input n0 p.ops inp hq.2]
    · have rr := reg_lt (r := r) (by omega)
      have := regAt_ge r
      rw [val_congr (G := F4) (F := F1) fun k k1 k2 => by
        rw [hp.frame k (by omega) (by unfold regAt regBase at *; omega), f31 k (by omega) (by omega)]]
      exact pre.regs r (by omega) (by omega)

end Mid

#assert_std_axioms mid_spec

end Dreggference.Evm.P3OrdinaryFront
