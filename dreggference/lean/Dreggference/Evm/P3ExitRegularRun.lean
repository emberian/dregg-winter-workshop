-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3ExitCellSums
import Dreggference.Evm.P3ExitTailRun
import Dreggference.Evm.P3ExitExtra

/-!
# The deployed ExitP round evaluator returns the round gates' closed forms and the kernel's

`P3ExitRegular.privateProfile kernel` (what `ExitP.linkAt` deploys as the regular evaluator)
reads the gate point `u`, the table point `v` and `γ` from the call data, evaluates the round gates
of the 22 dense ports (`evaluatePoint`) and adds the extra kernel's two forms (`extra`).

* `evaluate_spec`: from memory holding the points where `readPoints` leaves them, and zero words
  at `0xa00` and `0xa20`, `evaluatePoint` leaves `krConstClosed exitCells` at `0xa80`,
  `krMatrixClosed exitCells` at `0xc40` and the 119 kernel inputs `kernelRegs u v g` where `extra`
  reads them (`KIn`). Stage by stage: the lane weights (`eqs_spec`), the two round blocks
  (`wide_spec`, `narrow_spec`), the constant tail (`constantTail_run`), the shift table
  (`shifts_spec`), the lanes' stencil (`lanes_run`) and the closing block; the blocks' sums over
  the cells are the closed forms' (`P3ExitCellSums`).
* `exit_frame`: for the compiled bytes, a Jaune frame started at byte 0 on an empty stack with empty
  memory returns exactly `exitOut u v g`, the round gates' and the kernel's shares of the ExitP
  closing values (`P3ExitRounds.exit_close_closed`), if it returns normally. Partial correctness.

The path block adds its sums to the words at `0xa00` and `0xa20`, which nothing writes before it:
a call frame starts with empty memory (`hMem`), which is true of every call.
-/

namespace Dreggference.Evm.P3ExitRegularRun
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken IsRevertOrHalt)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_inj rep_add)
open Dreggference.Evm.P3WideLine (Fx Ln Good)
open Dreggference.Evm.P3RegularS03Run
open Dreggference.Evm.P3ExitBlocksRun (EPts rw mB portsW hi2 portsN sameR nextR extraN BlockOut WideOut
  dummySame dummyNext wide_spec narrow_spec)
open Dreggference.Evm.P3OrdinaryTape
open scoped Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3PolyNorm (Px toPx lsub ln_px two_F)
open Dreggference.Evm.P3OrdinaryProg (Returns returns_haltOk returns_error return_two)
open Dsig.Piop CommRingOps LawfulCommRing
open PanZk.Keccak.Keccak256Slab (rcF)
set_option autoImplicit false

/-! ## The blocks' address facts -/

/-- The lanes block of ExitP's evaluator. -/
def lanesX : Ln := P3EqTable.lanes 0x1000 0x1400 0x2a00 0x2200 0x900 0xa60 0xa40

theorem lanesX_apart : P3RoundLanes.Apart 0x1000 0x1400 0x2a00 0x2200 0x900 0xa60 0xa40 := by
  constructor <;> (try simp only [P3RoundLanes.Scr]) <;> decide

def ST : List Nat := (List.range 20).map (fun e => 0x400 + 32 * e) ++ (List.range 32).map (fun e => 0x1000 + 32 * e) ++
  (List.range 24).map (fun e => 0x3400 + 32 * e) ++ (List.range 32).map (fun e => 0x2c00 + 32 * e) ++
  (List.range 24).map (fun e => 0x3840 + 32 * e) ++ [0x3820] ++ [0x920]
def SL : List Nat := (List.range 32).map (fun e => 0x1000 + 32 * e) ++ (List.range 32).map (fun e => 0x1400 + 32 * e) ++
  (List.range 64).map (fun e => 0x2200 + 32 * e) ++ [0x900]
def SC : List Nat := [0xa60] ++ [0xa00] ++ [0xa20] ++ [0x920] ++ [0xa40] ++ [0x2200]

theorem goodT : ∀ a ∈ ST, Good a = true := by decide +kernel
theorem goodL : ∀ a ∈ SL, Good a = true := by decide +kernel
theorem goodC : ∀ a ∈ SC, Good a = true := by decide +kernel

theorem okT : P3ExitRegular.constantTail.ok ST = true := by decide +kernel
theorem okL : lanesX.ok SL = true := by decide +kernel
theorem okC : P3ExitRegular.close.ok SC = true := by decide +kernel

theorem outT : 0xa80 ∈ P3ExitRegular.constantTail.out ST ∧ 0x4000 + 32 * 117 ∈ P3ExitRegular.constantTail.out ST ∧
    0x4000 + 32 * 118 ∈ P3ExitRegular.constantTail.out ST := by decide +kernel
theorem outL : 0xa60 ∈ lanesX.out SL ∧ 0xa40 ∈ lanesX.out SL := by decide +kernel
theorem outC : 0xc40 ∈ P3ExitRegular.close.out SC := by decide +kernel

theorem writesT : ∀ b ∈ P3ExitRegular.constantTail.writes, b = 0xa80 ∨ (0x1800 ≤ b ∧ b + 32 ≤ 0x18e0) ∨
    (0xc00 ≤ b ∧ b + 32 ≤ 0xce0) ∨ (0x3400 ≤ b ∧ b + 32 ≤ 0x3700) ∨ b = 0x4ea0 ∨ b = 0x4ec0 := by decide +kernel
theorem writesL : ∀ b ∈ lanesX.writes,
    (0x2a00 ≤ b ∧ b + 32 ≤ 0x2aa0) ∨ b = 0xc00 ∨ b = 0xc20 ∨ b = 0xc40 ∨ b = 0xa60 ∨ b = 0xa40 := by decide +kernel
theorem writesC : ∀ b ∈ P3ExitRegular.close.writes, 0xc00 ≤ b ∧ b + 32 ≤ 0xc60 := by decide +kernel

theorem closeX_nf : (toPx (lsub P3ExitRegular.close .ld 0xc40)).nf =
    (Px.a (.m (.v 0xa60) (.v 0xa00)) (.m (.v 0xa20) (.m (.v 0x920) (.m (.v 0xa40) (.v 0x2200))))).nf := by
  decide +kernel

#assert_std_axioms lanesX_apart goodT goodL goodC okT okL okC outT outL outC writesT writesL writesC closeX_nf

/-- **ExitP's closing block** leaves `krMatrixClosed` at `0xc40` from the stencils and the two
cell agreements. -/
theorem closeX_matrix (ρ : Nat → F) (cs : List (Nat × Nat × BitVec 64)) (U V uL uH vL vH : List F) (g : F)
    (hlin : ρ 0xa60 = krSame U V uL vL g)
    (hsame : ρ 0xa00 = total (cs.map fun x => mul (tab uH x.1) (tab vH x.1)))
    (hnext : ρ 0xa20 = total (cs.map fun x => mul (tab uH x.1) (tab vH x.2.1)))
    (hg : ρ 0x920 = mul g g) (hlane : ρ 0xa40 = total ((List.range 25).map fun j => mul (tab uL j) (tab vL j)))
    (hcorr : ρ 0x2200 = opCorr U V .id) :
    Ln.run P3ExitRegular.close ρ 0xc40 = krMatrixClosed cs U V uL uH vL vH g := by
  rw [ln_px ρ _ _ _ closeX_nf]
  show add (mul (ρ 0xa60) (ρ 0xa00)) (mul (ρ 0xa20) (mul (ρ 0x920) (mul (ρ 0xa40) (ρ 0x2200)))) = _
  rw [hlin, hsame, hnext, hg, hlane, hcorr, krMatrixClosed, krNext, mul_comm (krSame U V uL vL g)]
  congr 2
  ac_rfl

#assert_std_axioms closeX_matrix

/-! ## The kernel's inputs -/

section Regs
open Dreggference.Evm.P3ExitTape (kernelRegs bitsOn)
open Dsig.Piop.Twist (sumTo sumTo_congr sum_eq_mul_eq_mle)
variable (u v : List F) (g : F)

theorem bitsVal_on (U : List F) (hU : U.length = 6) (c : BitVec 64) : bitsVal U c = bitsOn c U := by
  rw [bitsVal, ← sum_eq_mul_eq_mle, hU, bitsOn, total_range]
  apply sumTo_congr
  intro b _
  rw [tab_eq two_F, mul_comm]

theorem kr_u (i : Nat) (hi : i < 20) : kernelRegs u v g (2 + i) = u.getD i zero := by
  unfold kernelRegs
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 2 + i - 2 = i by omega]

theorem kr_v (i : Nat) (hi : i < 20) : kernelRegs u v g (2 + (20 + i)) = v.getD i zero := by
  unfold kernelRegs
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2 + (20 + i) - 22 = i by omega]

theorem kr_g : kernelRegs u v g (2 + 40) = g := rfl

theorem kr_lu (i : Nat) (hi : i < 4) : kernelRegs u v g (43 + i) = tab ((u.drop 6).take 5) (25 + i) := by
  unfold kernelRegs
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), show 43 + i - 43 = i by omega]

theorem kr_lv (i : Nat) (hi : i < 4) : kernelRegs u v g (47 + i) = tab ((v.drop 6).take 5) (25 + i) := by
  unfold kernelRegs
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega), show 47 + i - 47 = i by omega]

theorem kr_corr (hu : u.length = 20) (hv : v.length = 20) (i : Nat) (hi : i < 64) :
    kernelRegs u v g (51 + i) = P3RoundShifts.corrC (u.take 6) (v.take 6) i := by
  unfold kernelRegs
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega), show 51 + i - 51 = i by omega, total_range]
  unfold P3RoundShifts.corrC
  rw [show (u.take 6).length = 6 by simp [hu]]

/-- Rows 3 to 26 are rows 0 to 23 with rows 0 to 2 and 24 to 26 added, in characteristic two. -/
theorem rows_shift (f : Nat → F) :
    total ((List.range 24).map fun r => f (r + 3)) =
      add (total ((List.range 24).map f)) (total (P3ExitRegular.dummyRows.map f)) := by
  have h := P3PolyNorm.px_eq two_F f (P3PolyNorm.Px.sum ((List.range 24).map fun r => .v (r + 3)))
    (.a (P3PolyNorm.Px.sum ((List.range 24).map .v)) (P3PolyNorm.Px.sum (P3ExitRegular.dummyRows.map .v)))
    (by decide +kernel)
  rw [P3PolyNorm.eval_sum, List.map_map] at h
  show _ = add _ _
  refine h.trans ?_
  show add ((P3PolyNorm.Px.sum _).eval f) ((P3PolyNorm.Px.sum _).eval f) = _
  rw [P3PolyNorm.eval_sum, P3PolyNorm.eval_sum, List.map_map, List.map_map]
  rfl

theorem kr_115 : kernelRegs u v g 115 = dummySame u v :=
  rows_shift fun r => mul (rw u 15 r) (rw v 15 r)

theorem kr_116 : kernelRegs u v g 116 = dummyNext u v :=
  rows_shift fun r => mul (rw u 15 r) (rw v 15 (r + 1))

theorem kr_117 : kernelRegs u v g 117 = total ((List.range 24).map fun k => rw u 15 (k + 3)) := rfl

theorem kr_118 (hu : u.length = 20) : kernelRegs u v g 118 =
    total ((List.range 24).map fun k => mul (rw u 15 (k + 3)) (bitsVal (u.take 6) (rcF k))) := by
  show total ((List.range 24).map fun r => mul (rw u 15 (r + 3)) (bitsOn (P3ExitGraph.rcAt 22 r) (u.take 6))) = _
  refine total_map_congr fun r _ => ?_
  rw [bitsVal_on (u.take 6) (by simp [hu]),
    show P3ExitGraph.rcAt 22 r = rcF r by unfold P3ExitGraph.rcAt; simp [P3ExitGraph.short]]

end Regs

#assert_std_axioms bitsVal_on kr_u kr_v kr_lu kr_lv kr_corr rows_shift kr_115 kr_116 kr_118

/-! ## The evaluator -/

section Eval
open Dreggference.Evm.P3ExitTape (kernelRegs exitCells)
open Dreggference.Evm.P3ExitCellSums (cells_one cells_iota cells_same cells_next)

/-- After the constant part: the points, the lane weights, the cells' two agreements, the round
gates' constant and the dummy ports' four round sums. -/
structure AfterConst (u v : List F) (g : F) (G : Nat → UInt8) : Prop where
  pts : EPts u v g G
  ul : Words G 0x1000 32 (tab ((u.drop 6).take 5))
  vl : Words G 0x1400 32 (tab ((v.drop 6).take 5))
  sr : val G 0xa00 = rep (total (exitCells.map fun x => mul (tab (u.drop 11) x.1) (tab (v.drop 11) x.1)))
  nr : val G 0xa20 = rep (total (exitCells.map fun x => mul (tab (u.drop 11) x.1) (tab (v.drop 11) x.2.1)))
  off : val G 0xa80 = rep (krConstClosed exitCells (u.take 6) ((u.drop 6).take 5) (u.drop 11) g)
  saved : ∀ i, i < 4 → val G (0x4000 + 32 * (115 + i)) = rep (kernelRegs u v g (115 + i))

variable {u v : List F} {g : F}
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}
variable (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
include hR hE hfn hrank

/-- **ExitP's constant part**: the two round blocks and the constant tail leave the cells' two
agreements at `0xa00` and `0xa20`, the round gates' constant at `0xa80` and registers 115 to 118. -/
theorem constant_spec (hu : u.length = 20) (hv : v.length = 20) {M : Nat → UInt8} (h0 : EPts u v g M)
    (ul0 : Words M 0x1000 32 (tab ((u.drop 6).take 5))) (vl0 : Words M 0x1400 32 (tab ((v.drop 6).take 5)))
    (hz0 : val M 0xa00 = rep zero) (hz1 : val M 0xa20 = rep zero) :
    EvmHoare fns ctx rank hidden (Line w M []) (fun s => ∃ G, Line w G [] s ∧ AfterConst u v g G) R
      P3ExitRegular.constantPart := by
  show EvmHoare _ _ _ _ _ _ _ (.seq (P3ExitRegular.blockRounds true) (.seq (P3ExitRegular.blockRounds false)
    P3ExitRegular.constantTail.stmt))
  refine hoare_seq (wide_spec hR hE hfn hrank hu hv h0 hz0 hz1)
    (hoare_lift fun G3 ⟨p3, s3, n3, wt3, r115, r116, du3, k3⟩ => ?_)
  have ul3 := ul0.keep k3 (by decide) fun e he => by unfold WideOut; omega
  have vl3 := vl0.keep k3 (by decide) fun e he => by unfold WideOut; omega
  refine hoare_seq (narrow_spec hR hE hfn hrank hu hv p3 s3 n3 wt3)
    (hoare_lift fun G4 ⟨p4, s4, n4, wt4, tu4, a4, k4⟩ => ?_)
  have ul4 := ul3.keep k4 (by decide) fun e he => by unfold BlockOut; omega
  have vl4 := vl3.keep k4 (by decide) fun e he => by unfold BlockOut; omega
  have du4 := du3.keep k4 (by decide) fun e he => by unfold BlockOut; omega
  have r115' := one_keep r115 k4 (by decide) (by unfold BlockOut; omega)
  have r116' := one_keep r116 k4 (by decide) (by unfold BlockOut; omega)
  refine hoare_weaken (fun _ h => h) (fun t ⟨G5, ht, o5, k5⟩ => ⟨G5, ht, ?_⟩) (fun _ h => h)
    (ln_at hR hfn hrank P3ExitRegular.constantTail ST goodT okT
      (ex_app (ex_app (ex_app (ex_app (ex_app (ex_app (ex_words p4.u) (ex_words ul4)) (ex_words wt4)) (ex_words tu4))
        (ex_words du4)) (ex_one a4)) (ex_one p4.g2)))
  have tr := P3ExitTailRun.constantTail_run (vals G4) u hu (tab ((u.drop 6).take 5))
    (fun k => add (rw u 15 k) (mul (rw u 13 k) (hi2 u))) (rw u 13) (fun k => rw u 15 (k + 3)) (hi2 u) (mul g g)
    (fun i hi => vals_words p4.u hi) (fun j hj => vals_words ul4 (by omega)) (fun k hk => vals_words wt4 hk)
    (fun k hk => vals_words tu4 (by omega)) (fun k hk => vals_words du4 hk) (vals_of a4) (vals_of p4.g2)
  have w5 : ∀ a, (a + 32 ≤ 0xa80 ∨ (0xaa0 ≤ a ∧ a + 32 ≤ 0xc00) ∨ (0xce0 ≤ a ∧ a + 32 ≤ 0x1800) ∨
      (0x18e0 ≤ a ∧ a + 32 ≤ 0x3400) ∨ (0x3700 ≤ a ∧ a + 32 ≤ 0x4ea0)) →
      ∀ b ∈ P3ExitRegular.constantTail.writes, a + 32 ≤ b ∨ b + 32 ≤ a := fun a ha b hb => by
    have := writesT b hb; omega
  refine ⟨p4.keep k5 fun a h1 h2 => w5 a (.inl (by omega)),
    ul4.keep k5 (by decide) fun e he => w5 _ (.inr (.inr (.inl ⟨by omega, by omega⟩))),
    vl4.keep k5 (by decide) fun e he => w5 _ (.inr (.inr (.inl ⟨by omega, by omega⟩))), ?_, ?_, ?_, ?_⟩
  · rw [one_keep s4 k5 (by decide) (w5 _ (.inl (by decide))), cells_same u v hu hv, zero_add]
  · rw [one_keep n4 k5 (by decide) (w5 _ (.inl (by decide))), cells_next u v hu hv, zero_add]
  · rw [o5 _ outT.1, tr.1, krConstClosed, cells_one u hu, cells_iota u hu, mul_comm (total ((List.range 25).map _))]
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [one_keep r115' k5 (by decide) (w5 _ (.inr (.inr (.inr (.inr ⟨by decide, by decide⟩))))), kr_115]
    · rw [one_keep r116' k5 (by decide) (w5 _ (.inr (.inr (.inr (.inr ⟨by decide, by decide⟩))))), kr_116]
    · rw [o5 _ outT.2.1, tr.2.1, kr_117]
    · rw [o5 _ outT.2.2, tr.2.2, kr_118 u v g hu]

#assert_std_axioms constant_spec

/-- **ExitP's evaluator stages.** From memory holding the gate point, the table point, `γ` and
`γ²` where `readPoints` puts them, and zero words at `0xa00` and `0xa20`, `evaluatePoint` leaves the
round gates' constant at `0xa80` and their matrix reading at `0xc40`, both in closed form, and the
kernel's 119 inputs where `extra` reads them; or halts exceptionally. -/
theorem evaluate_spec (hu : u.length = 20) (hv : v.length = 20) {M : Nat → UInt8} (h0 : EPts u v g M)
    (hz0 : val M 0xa00 = rep zero) (hz1 : val M 0xa20 = rep zero) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun s => ∃ G, Line w G [] s ∧
        val G 0xa80 = rep (krConstClosed exitCells (u.take 6) ((u.drop 6).take 5) (u.drop 11) g) ∧
        val G 0xc40 = rep (krMatrixClosed exitCells (u.take 6) (v.take 6) ((u.drop 6).take 5) (u.drop 11)
          ((v.drop 6).take 5) (v.drop 11) g) ∧
        P3ExitExtra.KIn G (kernelRegs u v g)) R
      P3ExitRegular.evaluatePoint := by
  show EvmHoare _ _ _ _ _ _ _ (.seq (P3EqTable.eqs (0x400 + 32 * 6) 0x1000 5)
    (.seq (P3EqTable.eqs (0x400 + 32 * 20 + 32 * 6) 0x1400 5)
      (.seq P3ExitRegular.constantPart
        (.seq (P3EqTable.shifts 0x400 (0x400 + 32 * 20) 0x1a00 0x2200)
          (.seq lanesX.stmt P3ExitRegular.close.stmt)))))
  have l5 : ∀ (l : List F) (o : Nat), l.length = 20 → o + 5 ≤ 20 → ((l.drop o).take 5).length = 5 :=
    fun l o hl h => by simp [hl]; omega
  -- the lane weights
  refine hoare_seq (eqs_at hR hE hfn hrank (src := 0x400 + 32 * 6) (dst := 0x1000) (n := 5)
    (pts := (u.drop 6).take 5) (l5 u 6 hu (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (src_words h0.u 6 5 (by decide) _ fun i hi => getD_td u 6 5 i hi)) (hoare_lift fun G1 ⟨ul1, k1⟩ => ?_)
  have p1 := h0.keep k1 fun a h1 h2 => ⟨.inl (by omega), .inl (by omega)⟩
  have z01 := one_keep hz0 k1 (by decide) ⟨.inl (by decide), .inl (by decide)⟩
  have z11 := one_keep hz1 k1 (by decide) ⟨.inl (by decide), .inl (by decide)⟩
  refine hoare_seq (eqs_at hR hE hfn hrank (src := 0x400 + 32 * 20 + 32 * 6) (dst := 0x1400) (n := 5)
    (pts := (v.drop 6).take 5) (l5 v 6 hv (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i hi => by
      rw [show 0x400 + 32 * 20 + 32 * 6 + 32 * i = 0x680 + 32 * (6 + i) by omega, getD_td v 6 5 i hi]
      exact p1.v _ (by omega))) (hoare_lift fun G2 ⟨vl2, k2⟩ => ?_)
  have p2 := p1.keep k2 fun a h1 h2 => ⟨.inl (by omega), .inl (by omega)⟩
  have ul2 := ul1.keep k2 (by decide) fun e he => ⟨.inr (by omega), .inl (by omega)⟩
  have z02 := one_keep z01 k2 (by decide) ⟨.inl (by decide), .inl (by decide)⟩
  have z12 := one_keep z11 k2 (by decide) ⟨.inl (by decide), .inl (by decide)⟩
  -- the constant part
  refine hoare_seq (constant_spec hR hE hfn hrank hu hv p2 ul2 vl2 z02 z12) (hoare_lift fun G5 c5 => ?_)
  -- the shift table
  refine hoare_seq (P3RoundShifts.shifts_spec hR hE hfn hrank (u := 0x400) (v := 0x400 + 32 * 20)
    (scratch := 0x1a00) (corr := 0x2200) ⟨by decide, by decide, by decide, by decide, by decide⟩ (U := u.take 6)
    (V := v.take 6) (by simp [hu]) (by simp [hv]) (M := G5)
    (fun i hi => by rw [getD_take6 u i hi]; exact c5.pts.u i (by omega))
    (fun i hi => by
      rw [getD_take6 v i hi, show 0x400 + 32 * 20 + 32 * i = 0x680 + 32 * i by omega]
      exact c5.pts.v i (by omega))) (hoare_lift fun G6 ⟨cr6, k6'⟩ => ?_)
  have k6 : Keeps G5 G6 fun a => (a + 32 ≤ 0xc00 ∨ 0xce0 ≤ a) ∧ (a + 32 ≤ 0x1a00 ∨ 0x1e00 ≤ a) ∧
      (a + 32 ≤ 0x2200 ∨ 0x2a00 ≤ a) := fun a h96 ho =>
    val_congr fun k k1 k2 => k6' k (by omega) (by omega) (by omega) (by omega)
  have p6 := c5.pts.keep k6 fun a h1 h2 => ⟨.inl (by omega), .inl (by omega), .inl (by omega)⟩
  have ul6 := c5.ul.keep k6 (by decide) fun e he => ⟨.inr (by omega), .inl (by omega), .inl (by omega)⟩
  have vl6 := c5.vl.keep k6 (by decide) fun e he => ⟨.inr (by omega), .inl (by omega), .inl (by omega)⟩
  have off6 := one_keep c5.off k6 (by decide) ⟨.inl (by decide), .inl (by decide), .inl (by decide)⟩
  have sr6 := one_keep c5.sr k6 (by decide) ⟨.inl (by decide), .inl (by decide), .inl (by decide)⟩
  have nr6 := one_keep c5.nr k6 (by decide) ⟨.inl (by decide), .inl (by decide), .inl (by decide)⟩
  have sv6 : ∀ i, i < 4 → val G6 (0x4000 + 32 * (115 + i)) = rep (kernelRegs u v g (115 + i)) := fun i hi =>
    one_keep (c5.saved i hi) k6 (by omega) ⟨.inr (by omega), .inr (by omega), .inr (by omega)⟩
  -- the lanes' stencil
  refine hoare_seq (ln_at hR hfn hrank lanesX SL goodL okL
    (ex_app (ex_app (ex_app (ex_words ul6) (ex_words vl6)) (ex_words cr6)) (ex_one p6.gam)))
    (hoare_lift fun G7 ⟨o7, k7⟩ => ?_)
  have hU : (u.take 6).length = 6 := by simp [hu]
  have ln := P3RoundLanes.lanes_run lanesX_apart (vals G6)
  have lin7 : val G7 0xa60 = rep (krSame (u.take 6) (v.take 6) ((u.drop 6).take 5) ((v.drop 6).take 5) g) := by
    rw [o7 _ outL.1, show Ln.run lanesX (vals G6) 0xa60 = _ from ln.1, vals_of p6.gam,
      total_map_congr fun t ht => laneSum_congr _ _ _ (tab ((u.drop 6).take 5)) (tab ((v.drop 6).take 5))
        (P3RoundShifts.corrC (u.take 6) (v.take 6)) g (fun k hk => vals_words ul6 (by omega))
        (fun k hk => vals_words vl6 (by omega)) (fun s hs => vals_words cr6 hs) t
        (P3RoundLanes.piTable_lt t ht),
      P3RoundLanes.laneSum_lanesW, P3RoundLanes.lanesW_closed _ _ _ _ hU]
  have sl7 : val G7 0xa40 =
      rep (total ((List.range 25).map fun j => mul (tab ((u.drop 6).take 5) j) (tab ((v.drop 6).take 5) j))) := by
    rw [o7 _ outL.2, show Ln.run lanesX (vals G6) 0xa40 = _ from ln.2,
      P3RoundLanes.same_total (fun k => vals G6 (0x1000 + 32 * k)) (fun k => vals G6 (0x1400 + 32 * k))]
    congr 1
    exact total_map_congr fun j hj => by
      have := List.mem_range.1 hj
      rw [vals_words ul6 (show j < 32 by omega), vals_words vl6 (show j < 32 by omega)]
  have w7 : ∀ a, ((0x400 ≤ a ∧ a + 32 ≤ 0xa40) ∨ a = 0xa80 ∨ (0xc60 ≤ a ∧ a + 32 ≤ 0x2a00) ∨ 0x2aa0 ≤ a) →
      ∀ b ∈ lanesX.writes, a + 32 ≤ b ∨ b + 32 ≤ a := fun a ha b hb => by
    have := writesL b hb; omega
  have p7 := p6.keep k7 fun a h1 h2 => w7 a (.inl ⟨h1, by omega⟩)
  have ul7 := ul6.keep k7 (by decide) fun e he => w7 _ (.inr (.inr (.inl ⟨by omega, by omega⟩)))
  have vl7 := vl6.keep k7 (by decide) fun e he => w7 _ (.inr (.inr (.inl ⟨by omega, by omega⟩)))
  have cr7 : ∀ e, e < 64 → val G7 (0x2200 + 32 * e) = rep (P3RoundShifts.corrC (u.take 6) (v.take 6) e) :=
    fun e he => one_keep (cr6 e he) k7 (by omega) (w7 _ (.inr (.inr (.inl ⟨by omega, by omega⟩))))
  have off7 := one_keep off6 k7 (by decide) (w7 _ (.inr (.inl rfl)))
  have sr7 := one_keep sr6 k7 (by decide) (w7 _ (.inl ⟨by decide, by decide⟩))
  have nr7 := one_keep nr6 k7 (by decide) (w7 _ (.inl ⟨by decide, by decide⟩))
  have sv7 : ∀ i, i < 4 → val G7 (0x4000 + 32 * (115 + i)) = rep (kernelRegs u v g (115 + i)) := fun i hi =>
    one_keep (sv6 i hi) k7 (by omega) (w7 _ (.inr (.inr (.inr (by omega)))))
  -- the closing word
  refine hoare_weaken (fun _ h => h) (fun t ⟨G8, ht, o8, k8⟩ => ⟨G8, ht, ?_, ?_, ?_⟩) (fun _ h => h)
    (ln_at hR hfn hrank P3ExitRegular.close SC goodC okC
      (ex_app (ex_app (ex_app (ex_app (ex_app (ex_one lin7) (ex_one sr7)) (ex_one nr7)) (ex_one p7.g2))
        (ex_one sl7)) (ex_one (cr7 0 (by decide)))))
  · exact one_keep off7 k8 (by decide) fun b hb => by have := writesC b hb; omega
  · rw [o8 _ outC, closeX_matrix (vals G7) exitCells (u.take 6) (v.take 6) ((u.drop 6).take 5)
      (u.drop 11) ((v.drop 6).take 5) (v.drop 11) g (vals_of lin7) (vals_of sr7) (vals_of nr7) (vals_of p7.g2)
      (vals_of sl7) ((vals_of (cr7 0 (by decide))).trans (P3RegularS03.opCorr_id _ _ hU).symm)]
  · have w8 : ∀ a, (a + 32 ≤ 0xc00 ∨ 0xc60 ≤ a) → ∀ b ∈ P3ExitRegular.close.writes, a + 32 ≤ b ∨ b + 32 ≤ a :=
      fun a ha b hb => by have := writesC b hb; omega
    have p8 := p7.keep k8 fun a h1 h2 => w8 a (.inl (by omega))
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h20 : i < 20
      · rw [kr_u u v g i h20]; exact p8.u i h20
      · by_cases h40 : i < 40
        · have := kr_v u v g (i - 20) (by omega)
          rw [show 2 + (20 + (i - 20)) = 2 + i by omega] at this
          rw [this, show 0x400 + 32 * i = 0x680 + 32 * (i - 20) by omega]
          exact p8.v _ (by omega)
        · rw [show i = 40 by omega, kr_g]; exact p8.gam
    · rw [kr_lu u v g i hi, show 0x1320 + 32 * i = 0x1000 + 32 * (25 + i) by omega]
      exact one_keep (ul7 (25 + i) (by omega)) k8 (by omega) (w8 _ (.inr (by omega)))
    · rw [kr_lv u v g i hi, show 0x1720 + 32 * i = 0x1400 + 32 * (25 + i) by omega]
      exact one_keep (vl7 (25 + i) (by omega)) k8 (by omega) (w8 _ (.inr (by omega)))
    · rw [kr_corr u v g hu hv i hi]
      exact one_keep (cr7 i hi) k8 (by omega) (w8 _ (.inr (by omega)))
    · exact one_keep (sv7 i hi) k8 (by omega) (w8 _ (.inr (by omega)))

#assert_std_axioms evaluate_spec

end Eval

/-! ## The program -/

section Prog
open Dreggference.Evm.P3ExitTape (kernelRegs exitCells kernel kernelInputs kernelOps kernelTight)

/-- What the deployed ExitP round evaluator returns at the gate point `u`, the table point `v` and
`γ`: the round gates' constant plus the kernel's offset register, then their matrix reading plus
the kernel's linear register, packed. -/
def exitOut (u v : List F) (g : F) : Bytes :=
  word (rep (add (krConstClosed exitCells (u.take 6) ((u.drop 6).take 5) (u.drop 11) g)
      (den kernelInputs kernelOps (kernelRegs u v g) kernel.offset))) ++
    word (rep (add (krMatrixClosed exitCells (u.take 6) (v.take 6) ((u.drop 6).take 5) (u.drop 11)
      ((v.drop 6).take 5) (v.drop 11) g) (den kernelInputs kernelOps (kernelRegs u v g) kernel.linearAt)))

variable {ctx : CallContext}

theorem getD_u20 (u v : List F) (g : F) (hu : u.length = 20) (i : Nat) (hi : i < 20) :
    (u ++ v ++ [g]).getD i zero = u.getD i zero := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [hu]; omega), List.getElem?_append_left (by omega)]

theorem getD_v20 (u v : List F) (g : F) (hu : u.length = 20) (hv : v.length = 20) (i : Nat) (hi : i < 20) :
    (u ++ v ++ [g]).getD (20 + i) zero = v.getD i zero := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [hu, hv]; omega), List.getElem?_append_right (by omega), hu,
    show 20 + i - 20 = i by omega]

theorem getD_g20 (u v : List F) (g : F) (hu : u.length = 20) (hv : v.length = 20) :
    (u ++ v ++ [g]).getD 40 zero = g := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [hu, hv])]
  simp [hu, hv]

theorem val_zero32 (a : Nat) : val (fun _ => (0 : UInt8)) a = 0 := by
  unfold val
  rw [show rd (fun _ => (0 : UInt8)) a 32 = rd (fun _ => (0 : UInt8)) 0 32 from rd_congr fun _ _ _ => rfl]
  rfl

/-- **The deployed ExitP round evaluator's program.** From an empty stack and empty memory,
`privateProfile kernel`, with the gate point, the table point and `γ` in the call data as
`Calldata` lays them out, returns `exitOut u v g`, or halts exceptionally or reverts.
`kernelTight` is evaluated on every build. -/
theorem exit_spec (ht : kernelTight = true) (u v : List F) (g : F) (ws : List (BitVec 64)) (hu : u.length = 20)
    (hv : v.length = 20) (hcd : P3OrdinaryEvm.Calldata ctx.calldata (u ++ v ++ [g]) ws) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (fun s => s.machine.stack = [] ∧ s.machine.memory.data.size = 0)
      (fun _ => False) (Returns (exitOut u v g)) (P3ExitRegular.privateProfile kernel).main := by
  have hR := returns_haltOk (exitOut u v g)
  have hE := returns_error (exitOut u v g)
  have hRev := P3OrdinaryEvm.returns_revert (exitOut u v g)
  have hfn : P3Wide.fns[0]? = some P3Wide.productFn := rfl
  have hrank : 0 < P3Wide.fns.size := by decide
  have hlen : (u ++ v ++ [g]).length = 41 := by simp [hu, hv]
  intro s ⟨hs, hm⟩
  refine (show EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (Line s.world (mb s.machine.memory) []) (fun _ => False)
    (Returns (exitOut u v g))
    (.seq (EvmDsl.require (EvmDsl.eAnd (EvmDsl.eIsZero EvmDsl.eCallvalue)
        (EvmDsl.eEq EvmDsl.eCalldataSize (EvmDsl.pushNat 1152))) "InvalidExitRegularWiring()")
      (.seq (P3EqTable.readPoints 0x4000 41 0x400 (0x400 + 32 * (41 - 1)))
        (.seq P3ExitRegular.evaluatePoint (P3ExitRegular.extra kernel))))
    from ?_) s ⟨rfl, rfl, by rw [hs]; rfl⟩
  -- the call checks
  have hc : EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (Line s.world (mb s.machine.memory) [])
      (fun t => ∃ c, Line s.world (mb s.machine.memory) [c] t) (Returns (exitOut u v g))
      (EvmDsl.eAnd (EvmDsl.eIsZero EvmDsl.eCallvalue) (EvmDsl.eEq EvmDsl.eCalldataSize (EvmDsl.pushNat 1152))) := by
    show EvmHoare _ _ _ _ _ _ _ (.seq (EvmDsl.eEq EvmDsl.eCalldataSize (EvmDsl.pushNat 1152))
      (.seq (.seq EvmDsl.eCallvalue (.prim (.coreOp 0x15))) (.prim (.coreOp 0x16))))
    refine hoare_seq (P3OrdinaryFetch.line_bin_ctx hR (fun st => P3OrdinaryFetch.line_calldatasize hR st)
      (fun a c st => P3OrdinaryFetch.pcore_bin _ _ 0x14 (.inl rfl) a c st) []) (hoare_ex fun v1 => ?_)
    refine hoare_seq (M := fun t => ∃ z, Line s.world (mb s.machine.memory) [z, v1] t)
      (hoare_seq (P3OrdinaryFetch.line_callvalue hR [v1]) (hoare_ex fun c => hoare_weaken (fun _ h => h)
        (fun t h => ⟨_, h⟩) (fun _ h => h)
        (prun_sound hR (.prim (.coreOp 0x15)) (σ := (mb s.machine.memory, [if c = 0 then 1 else 0, v1])) rfl)))
      (hoare_ex fun z => ?_)
    obtain ⟨r, hr⟩ := P3OrdinaryFetch.pcore_bin ctx.calldata (mb s.machine.memory) 0x16 (.inr rfl) z v1 []
    exact hoare_weaken (fun _ h => h) (fun t h => ⟨r, h⟩) (fun _ h => h)
      (prun_sound hR (.prim (.coreOp 0x16)) (σ := (mb s.machine.memory, [r])) hr)
  refine hoare_seq (require_any hR hRev hc) ?_
  -- the points, and the two words the path block adds to
  have hz : ∀ k, mb s.machine.memory k = 0 := fun k => by simp [mb, Array.getD, hm]
  refine hoare_seq (M := fun t => ∃ G, Line s.world G [] t ∧ EPts u v g G ∧ val G 0xa00 = rep zero ∧
      val G 0xa20 = rep zero)
    (hoare_weaken (fun _ h => h) (fun t ⟨G, ht, hpts, hg2, _, hout⟩ => ⟨G, ht, ?_, ?_, ?_⟩) (fun _ h => h)
      (P3RoundInputs.readPoints_spec hR hE hfn hrank (table := 0x4000) (n := 41) (u := 0x400)
        (xs := fun i => (u ++ v ++ [g]).getD i zero) (F0 := mb s.machine.memory)
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
        (fun i hi => hcd.1 i (by rw [hlen]; exact hi)))) ?_
  rotate_left
  · refine ⟨fun e he => ?_, fun e he => ?_, ?_, ?_⟩
    · rw [hpts e (by omega), getD_u20 u v g hu e he]
    · have := hpts (20 + e) (by omega)
      rwa [show 0x400 + 32 * (20 + e) = 0x680 + 32 * e by omega, getD_v20 u v g hu hv e he] at this
    · have := hpts 40 (by decide)
      rwa [getD_g20 u v g hu hv] at this
    · rw [show (0x920 : Nat) = 0x400 + 32 * 41 from rfl, hg2]
      show rep (mul ((u ++ v ++ [g]).getD 40 zero) ((u ++ v ++ [g]).getD 40 zero)) = _
      rw [getD_g20 u v g hu hv]
  · rw [val_congr fun k h1 h2 => (hout k ⟨by omega, .inr (by omega), .inl (by omega), .inl (by omega)⟩).trans
      (hz k), val_zero32, P3OrdinaryFront.rep_zero]
  · rw [val_congr fun k h1 h2 => (hout k ⟨by omega, .inr (by omega), .inl (by omega), .inl (by omega)⟩).trans
      (hz k), val_zero32, P3OrdinaryFront.rep_zero]
  -- the stages and the kernel
  refine hoare_lift fun G hP => hoare_seq (evaluate_spec hR hE hfn hrank hu hv hP.1 hP.2.1 hP.2.2)
    (hoare_lift fun G' ⟨hc', hm', hk⟩ => ?_)
  have := P3ExitExtra.extra_spec (ctx := ctx) kernel (P3ExitExtra.kernel_fits ht)
    (P3ExitTape.kernelRegs_lawful u v g) (w := s.world) hk
  rw [P3ExitExtra.opsOf_kernel, hc', hm', ← rep_add, ← rep_add] at this
  exact this

#assert_std_axioms exit_spec

/-- **The deployed ExitP round evaluator.** For the bytes `code` that `EvmProg.compile` gives for
`P3ExitRegular.privateProfile kernel` (what `ExitP.linkAt` deploys as the regular evaluator), a
Jaune frame running `code` from the first byte on an empty stack with empty memory, with the call
data laid out as `Calldata`, returns exactly `exitOut u v g` if it returns normally: the packed
round gates' closed forms plus the kernel's two registers, the shares of the ExitP closing values
that `P3ExitRounds.exit_close_closed` names. `kernelTight` is evaluated on every build. -/
theorem exit_frame (ht : kernelTight = true) (u v : List F) (g : F) (ws : List (BitVec 64)) (hu : u.length = 20)
    (hv : v.length = 20) (hcd : P3OrdinaryEvm.Calldata ctx.calldata (u ++ v ++ [g]) ws) (code : ByteArray)
    (hc : (P3ExitRegular.privateProfile kernel).compile = .ok code) (hCode : ctx.code = code) (s : Frame.State)
    (hEmpty : s.machine.stack = []) (hMem : s.machine.memory.data.size = 0) :
    Returns (exitOut u v g) (Frame.run ⟨0, ctx, s⟩) :=
  Tactics.hoare_to_jaune_run hc hCode (P3OrdinaryEvm.returns_obs _) (fun _ h => h.elim)
    (exit_spec ht u v g ws hu hv hcd) s hEmpty ⟨hEmpty, hMem⟩

#assert_std_axioms exit_frame

end Prog

end Dreggference.Evm.P3ExitRegularRun
