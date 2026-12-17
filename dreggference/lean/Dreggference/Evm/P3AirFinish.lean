-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirRead

/-!
# The AIR verifiers' final check

`P3AirCommon.finish final` reads the claimed value `y` from call-data byte `final` and requires
`σ + wt · a = b · y` of the words at `sigma`, `wt`, `a`, `b`.

* `revert_any`, `must_spec`: a `must` that continues saw a nonzero word; its other branch reverts;
* `readF_src`: `readF` over any call-data position its source pushes;
* `finish_spec`: from memory whose words at `sigma`, `wt`, `a`, `b` hold `σ, W, A, B` and over the
  byte tables, `finish final` either reverts or continues with `σ + W·A = B·y`, `y` the element
  whose limbs the call data holds at `final`.

Partial correctness: any exceptional halt is allowed.
-/

namespace Dreggference.Evm.P3AirFinish
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken IsRevertOrHalt)
open Dreggference.Evm.P3WideTimes (word)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_add rep_inj)
open Dreggference.Evm.P3WideRead (hp hq Rows Limbs readV readV_eq)
open Dreggference.Evm.P3WideLine (Fx Good Agree fx_spec hoare_and')
open Dreggference.Evm.P3AirMaskTable (small_mod)
open Dsig.Piop CommRingOps
set_option autoImplicit false

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-! ## `must` -/

/-- `REVERT` ends the frame reverted or halted, from any state. -/
theorem revert_any (t : Frame.State) : IsRevertOrHalt (evalHaltOp hidden .revertOp ctx t) := by
  dsimp only [evalHaltOp, Jaune.HaltOp.step, Jaune.Frame.Exit.catchHalt, bind, Except.bind, pure, Except.pure]
  cases Jaune.Frame.State.popToNat (padHiddenStack hidden t) with
  | error e => rcases e with ⟨_, _⟩; simp [IsRevertOrHalt]
  | ok p1 =>
    dsimp only
    cases Jaune.Frame.State.popToNat p1.2 with
    | error e => rcases e with ⟨_, _⟩; simp [IsRevertOrHalt]
    | ok p2 =>
      dsimp only
      cases p2.2.chargeGas (p2.2.memoryExpansionCost [(p1.1, p2.1)]) with
      | error e => rcases e with ⟨_, _⟩; simp [IsRevertOrHalt]
      | ok _ => simp [IsRevertOrHalt]

/-- The reverting branch of `must`. -/
theorem must_else (hR : HaltOk R) (hRev : ∀ o, IsRevertOrHalt o → R o) {G : Nat → UInt8} (n : Nat)
    (hn : n < 2 ^ 64) (Q : Frame.State → Prop) :
    EvmHoare fns ctx rank hidden (Line w G []) Q R
      (EvmDsl.seqList [P3AirCommon.put 0 (P3AirCommon.c n), P3AirCommon.c 32, P3AirCommon.c 0,
        .halt .revertOp]) := by
  have e1 : prun ctx.calldata (P3AirCommon.put 0 (P3AirCommon.c n)) (G, []) = some (upd G 0 (word n), []) := by
    simp only [P3AirCommon.put, P3AirCommon.c, EvmDsl.mstore, EvmDsl.seqList, prun, prun_pushNat,
      Option.bind_some, P3OrdinaryProg.pstep_mstore, small_mod hn, small_mod (x := 0) (by decide)]
  have e2 : ∀ (H : Nat → UInt8) (st : List Nat) (k : Nat), k < 2 ^ 64 →
      prun ctx.calldata (P3AirCommon.c k) (H, st) = some (H, k :: st) := fun H st k hk => by
    simp only [P3AirCommon.c, prun_pushNat, small_mod hk]
  show EvmHoare _ _ _ _ _ _ _ (.seq _ (.seq _ (.seq _ (.halt .revertOp))))
  exact hp hR e1 (hp hR (e2 _ _ 32 (by decide)) (hp hR (e2 _ _ 0 (by decide))
    (Tactics.hoare_halt fun s _ => hRev _ (revert_any s))))

/-- **A `must` that continues saw a nonzero word**; its other branch reverts. -/
theorem must_spec (hR : HaltOk R) (hRev : ∀ o, IsRevertOrHalt o → R o) {G : Nat → UInt8} {x : EvmStmt}
    {Q : (Nat → UInt8) → Prop} {P : Nat → Prop} (n : Nat) (hn : n < 2 ^ 64)
    (hx : EvmHoare fns ctx rank hidden (Line w G []) (fun t => ∃ G' v, Q G' ∧ P v ∧ Line w G' [v] t) R x) :
    EvmHoare fns ctx rank hidden (Line w G []) (fun t => ∃ G', Q G' ∧ Line w G' [] t ∧ ∃ v, P v ∧ v ≠ 0) R
      (P3AirCommon.must x n) := by
  refine hoare_seq (M := fun t => ∃ G' v, Q G' ∧ P v ∧ Line w G' [v] t) hx ?_
  intro s ⟨G', v, hq, hv, hs⟩
  refine hoare_if hR (Pt := fun t => Line w G' [] t ∧ v ≠ 0) (Pe := Line w G' [])
    (fun a b ⟨G'', hq', h1, h2⟩ k e => ⟨G'', hq', line_stable w G'' [] a b h1 k e, h2⟩)
    (Tactics.hoare_skip fun _ h => ⟨G', hq, h.1, v, hv, h.2⟩) (must_else hR hRev n hn _) s ?_
  exact P3OrdinaryRun.branch_of_line (fun hc t ht => ⟨ht, hc⟩) (fun _ t ht => ht) hs

#assert_std_axioms revert_any must_else must_spec

/-! ## The claimed value and the final check -/

/-- **`readF`** at the byte tables over the call-data position its source pushes. -/
theorem readF_src (cd : Bytes) (G : Nat → UInt8) {src : EvmStmt} {x : Nat}
    (hs : prun cd (EvmDsl.eCalldataLoad src) (G, []) = some (G, [x])) :
    prun cd (P3Wide.readF 0x2400 src) (G, []) = some (G, [readV 0x2400 G x]) := by
  open Dreggference.Evm.P3WideRead in
  have c0 := fun x => chunk0_run (T := 0x2400) (by decide) cd G x
  have c1 := fun x t => chunk_run (T := 0x2400) (by decide) cd G x 1 t (by decide) (by decide)
  have c2 := fun x t => chunk_run (T := 0x2400) (by decide) cd G x 2 t (by decide) (by decide)
  rw [P3WideRead.readF_eq (T := 0x2400), P3WideRead.prun_seqList,
    show (List.range 3).flatMap (P3WideRead.chunkL 0x2400) = P3WideRead.chunkL 0x2400 0 ++
      (P3WideRead.chunkL 0x2400 1 ++ P3WideRead.chunkL 0x2400 2) by simp [List.range_succ]]
  generalize P3WideRead.chunkL 0x2400 0 = C0 at c0 ⊢
  generalize P3WideRead.chunkL 0x2400 1 = C1 at c1 ⊢
  generalize P3WideRead.chunkL 0x2400 2 = C2 at c2 ⊢
  have hc : [EvmDsl.eCalldataLoad src].foldlM (fun σ s => prun cd s σ) (G, []) = some (G, [x]) := by
    show (prun cd _ (G, [])).bind (fun b => some b) = _
    rw [hs]; rfl
  refine P3WideRead.fold_app (P3WideRead.fold_app hc (P3WideRead.fold_app (c0 _)
    (P3WideRead.fold_app (c1 _ _) (c2 _ _)))) ?_
  simp only [List.foldlM_cons, List.foldlM_nil, P3WideRead.swap1_run, P3WideRead.pop_run,
    P3WideRead.bind_some', Option.pure_def, readV, Nat.reduceMul]

/-- **The final check**: over the byte tables, from words `σ, W, A, B` at `sigma`, `wt`, `a`, `b`,
`finish final` either reverts or continues with `σ + W·A = B·y`, where the call data holds `y`'s
limbs at `final`. -/
theorem finish_spec (hR : HaltOk R) (hRev : ∀ o, IsRevertOrHalt o → R o)
    (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank) (final : Nat) (hf : final < 2 ^ 64)
    {G : Nat → UInt8} (hT : Rows 0x2400 G) {σ W A B y : F} (hy : Limbs ctx.calldata final y)
    (vs : val G 0x480 = rep σ) (vw : val G 0x4a0 = rep W) (va : val G 0x580 = rep A)
    (vb : val G 0x5a0 = rep B) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun t => ∃ G', Line w G' [] t ∧ add σ (mul W A) = mul B y) R
      (P3AirCommon.finish final) := by
  -- `tmp ← y`
  have e0 : prun ctx.calldata (EvmDsl.eCalldataLoad (P3AirCommon.c final)) (G, []) =
      some (G, [P3OrdinaryPublic.cdw ctx.calldata final]) := by
    simp only [P3AirCommon.c, EvmDsl.eCalldataLoad, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some,
      small_mod hf]; rfl
  have e1 := readF_src ctx.calldata G e0
  rw [readV_eq (T := 0x2400) (by decide) hT hy] at e1
  let G1 := upd G 0x5e0 (word (rep y))
  have e2 : prun ctx.calldata (.seq (EvmDsl.pushNat 0x5e0) (.prim (.coreOp 0x52))) (G, [rep y]) =
      some (G1, []) := P3AirAdvance.store_run _ _ _ _ (by decide)
  show EvmHoare _ _ _ _ _ _ _ (.seq (.seq (P3Wide.readF 0x2400 (P3AirCommon.c final))
    (.seq (EvmDsl.pushNat 0x5e0) (.prim (.coreOp 0x52)))) _)
  refine hp hR (e := by simp only [prun, e1, Option.bind_some]; exact e2) ?_
  -- the check
  have v1 : ∀ q, q = 0x480 ∨ q = 0x4a0 ∨ q = 0x580 ∨ q = 0x5a0 → val G1 q = val G q := fun q hq =>
    P3OrdinaryFront.ap32 _ _ _ _ (by omega)
  let ρ : Nat → F := fun q => if q = 0x480 then σ else if q = 0x4a0 then W else if q = 0x580 then A else
    if q = 0x5a0 then B else y
  let S := [0x480, 0x4a0, 0x580, 0x5a0, 0x5e0]
  have hS : ∀ a ∈ S, Good a = true := by decide
  have hA : ∀ H : Nat → UInt8, (∀ k, 96 ≤ k → H k = G1 k) → Agree H ρ S := fun H hH a ha => by
    rw [val_congr fun r r1 r2 => hH r (by simp [S] at ha; omega)]
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · rw [v1 _ (.inl rfl), vs]; rfl
    · rw [v1 _ (.inr (.inl rfl)), vw]; rfl
    · rw [v1 _ (.inr (.inr (.inl rfl))), va]; rfl
    · rw [v1 _ (.inr (.inr (.inr rfl))), vb]; rfl
    · exact (P3OrdinaryRun.val_word _ _ (rep_lt _)).trans rfl
  let lhs : Fx := .xor (.ld 0x480) (.mul (.ld 0x4a0) (.ld 0x580))
  let rhs : Fx := .mul (.ld 0x5a0) (.ld 0x5e0)
  refine hoare_weaken (fun _ h => h) (fun t ⟨G', _, ht, v, hv, hv0⟩ => ⟨G', ht, hv hv0⟩) (fun _ h => h)
    (must_spec (Q := fun _ => True) (P := fun v => v ≠ 0 → add σ (mul W A) = mul B y) hR hRev 6 (by decide) ?_)
  show EvmHoare _ _ _ _ _ _ _ (.seq rhs.stmt (.seq lhs.stmt (.prim (.coreOp 0x14))))
  refine hoare_seq (fx_spec hR hfn hrank hS rhs (by decide) rfl (st := []) (hA G1 fun _ _ => rfl))
    (P3OrdinaryRun.hoare_ex fun G2 => hoare_and' fun h2 => ?_)
  refine hoare_seq (fx_spec hR hfn hrank hS lhs (by decide) rfl (st := [rep (rhs.eval ρ)]) (hA G2 h2))
    (P3OrdinaryRun.hoare_ex fun G3 => hoare_and' fun _ => ?_)
  refine hq hR (F' := G3) (st' := [if rep (lhs.eval ρ) = rep (rhs.eval ρ) then 1 else 0]) rfl
    fun t ht => ⟨G3, _, trivial, fun hc => ?_, ht⟩
  have e : rep (lhs.eval ρ) = rep (rhs.eval ρ) := by
    by_cases h : rep (lhs.eval ρ) = rep (rhs.eval ρ)
    · exact h
    · rw [ite_eq_right h] at hc; exact absurd rfl hc
  exact rep_inj e

#assert_std_axioms readF_src finish_spec

end Dreggference.Evm.P3AirFinish
