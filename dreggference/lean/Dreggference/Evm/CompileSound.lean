-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSoundSteps

/-!
# The compiler is correct over Jaune

For a program that `EvmProg.compile` accepts, running its bytes in Jaune gives the result of
`EvmProg.eval`:

* `emitStmt_correct_jaune`: the simulation, by induction on the statement, without fuel. It covers
  every construct (`skip`, `prim` with all six instruction families and `CALL`/`STATICCALL` into
  other frames, `halt`, `seq`, `ifNz`, `whileNz`, `callFn`).
* `evmCompile_sound_jaune_exit`: `ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s)`.
* `evmCompile_sound_jaune`: after `Jaune.settle f` the two results are equal.
-/

namespace Dreggference.Evm

set_option autoImplicit false

/-! ## 1. Hidden-Stack Stripping & `whileNz` Fuel Sufficiency -/

private theorem stripHiddenStack_setStateStack (base : Jaune.Frame.State)
    (loc : List Jaune.U256) (hidden : Nat) :
    stripHiddenStack hidden (setStateStack base (loc ++ List.replicate hidden 0)) =
      setStateStack base loc := by
  unfold stripHiddenStack
  simp only [setStateStack_setStateStack, setStateStack_stack, List.length_append,
    List.length_replicate, Nat.add_sub_cancel, List.take_left]

private theorem padHiddenStack_setStateStack (base : Jaune.Frame.State)
    (loc : List Jaune.U256) (hidden : Nat) :
    padHiddenStack hidden (setStateStack base loc) =
      setStateStack base (loc ++ List.replicate hidden 0) := rfl

private theorem evalWhileLoop_fuel_irrel (ctx : Jaune.CallContext)
    (evalCond evalBody : Jaune.Frame.State → StmtResult) (hidden : Nat)
    (hCond : ∀ s s', evalCond s = .cont s' → s'.machine.gasMeasure ≤ s.machine.gasMeasure)
    (hBody : ∀ s s', evalBody s = .cont s' → s'.machine.gasMeasure ≤ s.machine.gasMeasure) :
    ∀ (f₁ f₂ : Nat) (s : Jaune.Frame.State),
      s.machine.gasMeasure < f₁ → s.machine.gasMeasure < f₂ →
      evalWhileLoop ctx evalCond evalBody hidden f₁ s =
        evalWhileLoop ctx evalCond evalBody hidden f₂ s := by
  intro f₁
  induction f₁ with
  | zero => intro _ s h1 _; exact absurd h1 (Nat.not_lt_zero _)
  | succ f₁ ih =>
    intro f₂ s h1 h2
    cases f₂ with
    | zero => exact absurd h2 (Nat.not_lt_zero _)
    | succ f₂ =>
      unfold evalWhileLoop
      cases hjd : stepGlueJumpdest (padHiddenStack hidden s) with
      | error _ => rfl
      | ok sJd =>
        dsimp only
        have g1 := stepGlueJumpdest_gasMeasure hjd
        cases hc : evalCond (stripHiddenStack hidden sJd) with
        | halt _ => rfl
        | cont sCond =>
          dsimp only
          have g2 := hCond _ _ hc
          cases hiz : stepGlueIszero ctx (padHiddenStack hidden sCond) with
          | error _ => rfl
          | ok sIz =>
            dsimp only
            have g3 := stepGlueIszero_gasMeasure hiz
            cases hp2 : stepGluePush2 sIz 0 with
            | error _ => rfl
            | ok sP2 =>
              dsimp only
              have g4 := stepGluePush2_gasMeasure hp2
              cases hji : stepGlueJumpi sP2 with
              | error _ => rfl
              | ok pair =>
                rcases pair with ⟨izCond, sJi⟩
                dsimp only
                have g5 := stepGlueJumpi_gasMeasure hji
                by_cases hz : izCond = 0
                · simp only [hz, ↓reduceIte]
                  cases hb : evalBody (stripHiddenStack hidden sJi) with
                  | halt _ => rfl
                  | cont sAfter =>
                    dsimp only
                    have g6 := hBody _ _ hb
                    cases hbp2 : stepGluePush2 (padHiddenStack hidden sAfter) 0 with
                    | error _ => rfl
                    | ok sBp2 =>
                      dsimp only
                      have g7 := stepGluePush2_gasMeasure hbp2
                      cases hbj : stepGlueJump sBp2 with
                      | error _ => rfl
                      | ok sBack =>
                        dsimp only
                        have g8 := stepGlueJump_gasMeasure hbj
                        simp only [padHiddenStack_gasMeasure, stripHiddenStack_gasMeasure] at *
                        exact ih f₂ (stripHiddenStack hidden sBack) (by simp; omega) (by simp; omega)
                · simp only [hz, ↓reduceIte]

/-! ## 2. Statement Simulation Against `Jaune.Frame.run` (`emitStmt_correct_jaune`) -/

/-- Exact statement-level simulation predicate relating `Jaune.Frame.run` on compiled code with
    `evalStmt` on the structured IR. Continuation exhibits a Jaune execution prefix
    reaching the compiled next instruction with the simulated state and the saved stack. -/
def StmtSim (ctx : Jaune.CallContext) (basePc byteLen : Nat) (out : Option Nat)
    (below : List Jaune.U256) (sReal : Jaune.Frame.State) (specRes : StmtResult) : Prop :=
  match specRes with
  | .halt resSpec => ExitObsEq (Jaune.Frame.run ⟨basePc, ctx, sReal⟩) resSpec
  | .cont sSpec' =>
      ∃ (hOut : Nat) (loc' : List Jaune.U256) (base' : Jaune.Frame.State),
        out = some hOut ∧ loc'.length = hOut ∧ sSpec' = setStateStack base' loc' ∧
        RunPrefix ⟨basePc, ctx, sReal⟩
          ⟨basePc + byteLen, ctx, setStateStack base' (loc' ++ below)⟩

private theorem wfCode_emitStmt_of_check {fnOffsets : Array Nat} {rank h : Nat}
    {stmt : EvmStmt} {out : Option Nat} (hChk : checkStmtStack rank stmt h = .ok out) (pc : Nat) :
    wfCode (emitStmt fnOffsets stmt pc) = true :=
  emitStmt_wfCode fnOffsets stmt h out hChk pc

/-- A checked statement `stmt` laid out at `basePc`, beside its subroutines
(`FnsAt ctx.code fns fnOffsets rank`), runs in Jaune from `basePc` as
`evalStmt fns ctx rank stmt below.length` says, including gas, memory, world, substate, trail and
child frames. -/
theorem emitStmt_correct_jaune (fns : Array EvmFn) (fnOffsets : Array Nat) (ctx : Jaune.CallContext) :
    ∀ (rank : Nat), FnsAt ctx.code fns fnOffsets rank →
    ∀ (stmt : EvmStmt) (hIn : Nat) (out : Option Nat),
      checkStmtStack rank stmt hIn = .ok out →
      ∀ (basePc : Nat), CodeAt ctx.code basePc (emitStmt fnOffsets stmt basePc) →
      ∀ (base : Jaune.Frame.State) (loc below : List Jaune.U256),
        loc.length = hIn →
        StmtSim ctx basePc (stmtByteSize stmt) out below
          (setStateStack base (loc ++ below))
          (evalStmt fns ctx rank stmt below.length (setStateStack base loc)) := by
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ihRank =>
    intro hFns stmt
    induction stmt with
    | skip =>
      intro hIn out hChk basePc _ base loc below hLoc
      simp only [checkStmtStack, Except.ok.injEq] at hChk
      subst hChk
      unfold evalStmt; dsimp only [StmtSim]
      exact ⟨hIn, loc, base, rfl, hLoc, rfl, RunPrefix.refl⟩
    | prim p =>
      intro hIn out hChk basePc hAt base loc below hLoc
      unfold checkStmtStack at hChk
      simp only [bind, Except.bind, pure, Except.pure] at hChk
      cases hStep : primOpStepStack p hIn with
      | error _ => rw [hStep] at hChk; cases hChk
      | ok hNext =>
        rw [hStep] at hChk; injection hChk with hOut; subst hOut
        subst hLoc
        obtain ⟨n, hDec⟩ := primOpStepStack_some_nextOp hStep
        have hAt' : CodeAt ctx.code basePc (encodePrimOp p ++ []) := by simpa [emitStmt] using hAt
        obtain ⟨hGetOp, hSizeEq⟩ := hAt'.getOp_primOp hDec
        have hRunStep := jaune_run_at_nextOp (s := setStateStack base (loc ++ below)) hGetOp
        have hSuf := jaune_primOp_runNextOp_suffix basePc ctx p n base loc below
          (List.replicate below.length 0) hNext hStep hDec (by simp)
        unfold evalStmt evalPrimOp
        rw [hDec, padHiddenStack_setStateStack]
        dsimp only
        cases hr1 : runNextOpAt basePc ctx (setStateStack base (loc ++ below)) n with
        | halt out1 =>
          rw [hr1] at hRunStep hSuf
          cases hr2 : runNextOpJaune ctx (setStateStack base (loc ++ List.replicate below.length 0)) n with
          | cont _ => rw [hr2] at hSuf; exact False.elim hSuf
          | halt out2 =>
            rw [hr2] at hSuf
            dsimp only [StmtSim]
            rw [hRunStep]
            exact hSuf
        | cont s1 =>
          rw [hr1] at hRunStep hSuf
          cases hr2 : runNextOpJaune ctx (setStateStack base (loc ++ List.replicate below.length 0)) n with
          | halt _ => rw [hr2] at hSuf; exact False.elim hSuf
          | cont s2 =>
            rw [hr2] at hSuf
            dsimp only [StmtSim]
            rcases hSuf with ⟨loc', hLen', base', hEq1, hEq2⟩
            subst hEq1; subst hEq2
            refine ⟨hNext, loc', base', rfl, hLen', stripHiddenStack_setStateStack base' loc' below.length, ?_⟩
            refine RunPrefix.trans hRunStep ?_
            rw [hSizeEq]
            exact RunPrefix.refl

    | halt hop =>
      intro hIn out hChk basePc hAt base loc below hLoc
      unfold checkStmtStack at hChk
      simp only [bind, Except.bind, pure, Except.pure] at hChk
      cases hH : haltOpCheckStack hop hIn with
      | error _ => rw [hH] at hChk; cases hChk
      | ok _ =>
        rw [hH] at hChk; injection hChk with hOut; subst hOut
        subst hLoc
        have hAt' : CodeAt ctx.code basePc (encodeHaltOp hop ++ []) := by simpa [emitStmt] using hAt
        have hRun := jaune_run_at_haltOp (s := setStateStack base (loc ++ below)) hAt'
        have hSuf := jaune_haltOp_suffix hop ctx base loc below (List.replicate below.length 0) hH
        unfold evalStmt evalHaltOp
        dsimp only [StmtSim]
        rw [hRun, padHiddenStack_setStateStack]
        cases hop <;> exact hSuf
    | seq s1 s2 ih1 ih2 =>
      intro hIn out hChk basePc hAt base loc below hLoc
      unfold checkStmtStack at hChk
      simp only [bind, Except.bind] at hChk
      cases hChk1 : checkStmtStack rank s1 hIn with
      | error _ => rw [hChk1] at hChk; cases hChk
      | ok optMid =>
        rw [hChk1] at hChk
        cases optMid with
        | none => cases hChk
        | some hMid =>
          dsimp only at hChk
          have hWf1 := wfCode_emitStmt_of_check (fnOffsets := fnOffsets) hChk1 basePc
          have hWf2 := wfCode_emitStmt_of_check (fnOffsets := fnOffsets) hChk (basePc + stmtByteSize s1)
          have hAtSeq : CodeAt ctx.code basePc
              (emitStmt fnOffsets s1 basePc ++ emitStmt fnOffsets s2 (basePc + stmtByteSize s1)) := hAt
          have hAt1 : CodeAt ctx.code basePc (emitStmt fnOffsets s1 basePc) := hAtSeq.left hWf1
          have hAt2 : CodeAt ctx.code (basePc + stmtByteSize s1)
              (emitStmt fnOffsets s2 (basePc + stmtByteSize s1)) := by
            simpa [emitStmt_length] using hAtSeq.right hWf1 hWf2
          have hSim1 := ih1 hIn (some hMid) hChk1 basePc hAt1 base loc below hLoc
          unfold evalStmt
          cases hEv1 : evalStmt fns ctx rank s1 below.length (setStateStack base loc) with
          | halt res =>
            rw [hEv1] at hSim1
            exact hSim1
          | cont sMid =>
            rw [hEv1] at hSim1
            rcases hSim1 with ⟨hMid', locMid, baseMid, hEqMid, hLenMid, hSpecMid, hRun1⟩
            injection hEqMid with hEqMid; subst hEqMid; subst hSpecMid
            dsimp only
            have hSim2 := ih2 hMid out hChk (basePc + stmtByteSize s1) hAt2 baseMid locMid below hLenMid
            cases hEv2 : evalStmt fns ctx rank s2 below.length (setStateStack baseMid locMid) with
            | halt res =>
              rw [hEv2] at hSim2
              dsimp only [StmtSim] at hSim2 ⊢
              rw [RunPrefix.run_eq hRun1]
              exact hSim2
            | cont sEnd =>
              rw [hEv2] at hSim2
              rcases hSim2 with ⟨hOut, locEnd, baseEnd, hOutEq, hLenEnd, hSpecEnd, hRun2⟩
              dsimp only [StmtSim]
              refine ⟨hOut, locEnd, baseEnd, hOutEq, hLenEnd, hSpecEnd, ?_⟩
              refine RunPrefix.trans hRun1 ?_
              refine RunPrefix.trans hRun2 ?_
              simp only [stmtByteSize, Nat.add_assoc]
              exact RunPrefix.refl

    | ifNz thenS elseS ihThen ihElse =>
      intro hIn out hChk basePc hAt base loc below hLoc
      unfold checkStmtStack at hChk
      by_cases hZero : hIn < 1
      · simp only [hZero, ↓reduceIte] at hChk; cases hChk
      · simp only [hZero, ↓reduceIte, bind, Except.bind] at hChk
        cases hChkT : checkStmtStack rank thenS (hIn - 1) with
        | error _ => rw [hChkT] at hChk; cases hChk
        | ok rThen =>
          rw [hChkT] at hChk
          cases hChkE : checkStmtStack rank elseS (hIn - 1) with
          | error _ => rw [hChkE] at hChk; cases hChk
          | ok rElse =>
            rw [hChkE] at hChk
            cases loc with
            | nil => simp at hLoc; omega
            | cons condWord locRest =>
              have hRestLen : locRest.length = hIn - 1 := by simp at hLoc; omega
              let lThen := stmtByteSize thenS
              let lElse := stmtByteSize elseS
              let thenPc := basePc + 5
              let elsePc := basePc + 9 + lThen
              let joinPc := basePc + 10 + lThen + lElse
              have hWfT := wfCode_emitStmt_of_check (fnOffsets := fnOffsets) hChkT thenPc
              have hWfE := wfCode_emitStmt_of_check (fnOffsets := fnOffsets) hChkE (elsePc + 1)
              have hCap := hAt.offset_lt_65536
              have hLenIf : (emitStmt fnOffsets (.ifNz thenS elseS) basePc).length = 11 + lThen + lElse :=
                emitStmt_length fnOffsets (.ifNz thenS elseS) basePc
              have hElseLt : elsePc < 65536 := by omega
              have hJoinLt : joinPc < 65536 := by omega
              -- Peel every sub-fragment of `emitStmt fnOffsets (.ifNz thenS elseS) basePc` via `.left`/`.right`
              have hAtFull : CodeAt ctx.code basePc
                  ([0x15] ++ (encodePush2 elsePc ++ ([0x57] ++ (emitStmt fnOffsets thenS thenPc ++
                    (encodePush2 joinPc ++ ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b])))))))) := by
                simpa [emitStmt, List.append_assoc] using hAt
              have hWfAfterElse : wfCode (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b]) = true :=
                wfCode_append hWfE rfl
              have hWfElseBlock : wfCode ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b])) = true :=
                wfCode_append rfl hWfAfterElse
              have hWfJmpElse : wfCode ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b]))) = true :=
                wfCode_append rfl hWfElseBlock
              have hWfP2JTail : wfCode (encodePush2 joinPc ++ ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b])))) = true :=
                wfCode_append (encodePush2_wfCode _) hWfJmpElse
              have hWfThenTail : wfCode (emitStmt fnOffsets thenS thenPc ++ (encodePush2 joinPc ++ ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b]))))) = true :=
                wfCode_append hWfT hWfP2JTail
              have hWfJiTail : wfCode ([0x57] ++ (emitStmt fnOffsets thenS thenPc ++ (encodePush2 joinPc ++ ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b])))))) = true :=
                wfCode_append rfl hWfThenTail
              have hWfP2ETail : wfCode (encodePush2 elsePc ++ ([0x57] ++ (emitStmt fnOffsets thenS thenPc ++ (encodePush2 joinPc ++ ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b]))))))) = true :=
                wfCode_append (encodePush2_wfCode _) hWfJiTail
              have hAtIz : CodeAt ctx.code basePc ([0x15] ++ (encodePush2 elsePc ++ ([0x57] ++ (emitStmt fnOffsets thenS thenPc ++
                  (encodePush2 joinPc ++ ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b])))))))) := hAtFull
              have hAtP2E : CodeAt ctx.code (basePc + 1) (encodePush2 elsePc ++ ([0x57] ++ (emitStmt fnOffsets thenS thenPc ++
                  (encodePush2 joinPc ++ ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b]))))))) :=
                hAtFull.right rfl hWfP2ETail
              have hAtJi : CodeAt ctx.code (basePc + 4) ([0x57] ++ (emitStmt fnOffsets thenS thenPc ++
                  (encodePush2 joinPc ++ ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b])))))) := by
                have h := hAtP2E.right (encodePush2_wfCode _) hWfJiTail
                simpa [encodePush2_length, Nat.add_assoc] using h
              have hAtThenTail : CodeAt ctx.code thenPc (emitStmt fnOffsets thenS thenPc ++
                  (encodePush2 joinPc ++ ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b]))))) := by
                have h := hAtJi.right rfl hWfThenTail
                simpa [thenPc, Nat.add_assoc] using h
              have hAtThen : CodeAt ctx.code thenPc (emitStmt fnOffsets thenS thenPc) :=
                hAtThenTail.left hWfT
              have hAtP2J : CodeAt ctx.code (thenPc + lThen) (encodePush2 joinPc ++
                  ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b])))) := by
                have h := hAtThenTail.right hWfT hWfP2JTail
                simpa [lThen, emitStmt_length] using h
              have hAtJmpJoin : CodeAt ctx.code (thenPc + lThen + 3) ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b]))) := by
                have h := hAtP2J.right (encodePush2_wfCode _) hWfJmpElse
                simpa [encodePush2_length, Nat.add_assoc] using h
              have hAtElseJd : CodeAt ctx.code elsePc ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b])) := by
                have h := hAtJmpJoin.right rfl hWfElseBlock
                have hPcEq : thenPc + lThen + 3 + 1 = elsePc := by simp [thenPc, elsePc]; omega
                simpa [hPcEq] using h
              have hAtElseTail : CodeAt ctx.code (elsePc + 1) (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b]) :=
                hAtElseJd.right rfl hWfAfterElse
              have hAtElse : CodeAt ctx.code (elsePc + 1) (emitStmt fnOffsets elseS (elsePc + 1)) :=
                hAtElseTail.left hWfE
              have hAtJoinJd : CodeAt ctx.code joinPc [0x5b] := by
                have h := hAtElseTail.right hWfE rfl
                have hPcEq : elsePc + 1 + (emitStmt fnOffsets elseS (elsePc + 1)).length = joinPc := by
                  simp [joinPc, elsePc, lElse, emitStmt_length]; omega
                simpa [hPcEq] using h
              -- Now step ISZERO -> PUSH2 elsePc -> JUMPI in lockstep!
              have hRunIz := jaune_run_at_iszero (s := setStateStack base ((condWord :: locRest) ++ below)) hAtIz
              have hSufIz := stepGlueIszero_suffix ctx base condWord locRest below
                (List.replicate below.length 0) (by simp)
              unfold evalStmt
              rw [padHiddenStack_setStateStack]
              cases hIz1 : stepGlueIszero ctx (setStateStack base ((condWord :: locRest) ++ below)) with
              | error e1 =>
                rw [hIz1] at hRunIz hSufIz
                cases hIz2 : stepGlueIszero ctx (setStateStack base ((condWord :: locRest) ++ List.replicate below.length 0)) with
                | ok _ => rw [hIz2] at hSufIz; exact False.elim hSufIz
                | error e2 =>
                  rw [hIz2] at hSufIz; dsimp only [StmtSim]; rw [hRunIz]; exact hSufIz
              | ok sIz1 =>
                rw [hIz1] at hRunIz hSufIz
                cases hIz2 : stepGlueIszero ctx (setStateStack base ((condWord :: locRest) ++ List.replicate below.length 0)) with
                | error _ => rw [hIz2] at hSufIz; exact False.elim hSufIz
                | ok sIz2 =>
                  rw [hIz2] at hSufIz
                  rcases hSufIz with ⟨bIz, rfl, rfl⟩
                  dsimp only
                  have hRunP2 := jaune_run_at_push2 (s := setStateStack bIz ((Jaune.U256.eqCheck condWord 0 :: locRest) ++ below)) hAtP2E hElseLt
                  have hSufP2 := stepGluePush2_suffix bIz (Jaune.Nat.toU256 elsePc) 0
                    (Jaune.U256.eqCheck condWord 0 :: locRest) below (List.replicate below.length 0) (by simp)
                  cases hP21 : stepGluePush2 (setStateStack bIz ((Jaune.U256.eqCheck condWord 0 :: locRest) ++ below)) (Jaune.Nat.toU256 elsePc) with
                  | error e1 =>
                    rw [hP21] at hRunP2 hSufP2
                    cases hP22 : stepGluePush2 (setStateStack bIz ((Jaune.U256.eqCheck condWord 0 :: locRest) ++ List.replicate below.length 0)) 0 with
                    | ok _ => rw [hP22] at hSufP2; exact False.elim hSufP2
                    | error e2 => rw [hP22] at hSufP2; dsimp only [StmtSim]; rw [RunPrefix.run_eq hRunIz, hRunP2]; exact hSufP2
                  | ok sP21 =>
                    rw [hP21] at hRunP2 hSufP2
                    cases hP22 : stepGluePush2 (setStateStack bIz ((Jaune.U256.eqCheck condWord 0 :: locRest) ++ List.replicate below.length 0)) 0 with
                    | error _ => rw [hP22] at hSufP2; exact False.elim hSufP2
                    | ok sP22 =>
                      rw [hP22] at hSufP2
                      rcases hSufP2 with ⟨bP2, rfl, rfl⟩
                      dsimp only
                      have hPc4 : basePc + 1 + 3 = basePc + 4 := by omega
                      rw [hPc4] at hRunP2
                      have hRunJi := jaune_run_at_jumpi (base := bP2) (cond := Jaune.U256.eqCheck condWord 0)
                        (restStk := locRest ++ below) hAtJi hElseLt hAtElseJd.jumpable
                      have hSufJi := stepGlueJumpi_suffix bP2 (Jaune.Nat.toU256 elsePc) 0
                        (Jaune.U256.eqCheck condWord 0) locRest below (List.replicate below.length 0)
                      simp only [List.cons_append] at hRunIz hRunP2 hSufJi ⊢
                      cases hJi1 : stepGlueJumpi (setStateStack bP2 (Jaune.Nat.toU256 elsePc :: Jaune.U256.eqCheck condWord 0 :: (locRest ++ below))) with
                      | error e1 =>
                        rw [hJi1] at hRunJi hSufJi
                        cases hJi2 : stepGlueJumpi (setStateStack bP2 (0 :: Jaune.U256.eqCheck condWord 0 :: (locRest ++ List.replicate below.length 0))) with
                        | ok _ => rw [hJi2] at hSufJi; exact False.elim hSufJi
                        | error e2 => rw [hJi2] at hSufJi; dsimp only [StmtSim]; rw [RunPrefix.run_eq hRunIz, RunPrefix.run_eq hRunP2, hRunJi]; exact hSufJi
                      | ok pair1 =>
                        rcases pair1 with ⟨c1, sJi1⟩
                        rw [hJi1] at hRunJi hSufJi
                        cases hJi2 : stepGlueJumpi (setStateStack bP2 (0 :: Jaune.U256.eqCheck condWord 0 :: (locRest ++ List.replicate below.length 0))) with
                        | error _ => rw [hJi2] at hSufJi; exact False.elim hSufJi
                        | ok pair2 =>
                          rcases pair2 with ⟨c2, sJi2⟩
                          rw [hJi2] at hSufJi
                          rcases hSufJi with ⟨rfl, rfl, bJi, rfl, rfl⟩
                          rcases hRunJi with ⟨_, hRunJiEq⟩
                          dsimp only
                          rw [stripHiddenStack_setStateStack]
                          by_cases hz : Jaune.U256.eqCheck condWord 0 = 0
                          · -- THEN branch!
                            simp only [hz, ↓reduceIte] at hRunIz hRunP2 hRunJiEq ⊢
                            have hPc5 : basePc + 4 + 1 = thenPc := by simp [thenPc]
                            rw [hPc5] at hRunJiEq
                            have hSimT := ihThen (hIn - 1) rThen hChkT thenPc hAtThen bJi locRest below hRestLen
                            cases hEvT : evalStmt fns ctx rank thenS below.length (setStateStack bJi locRest) with
                            | halt res =>
                              rw [hEvT] at hSimT
                              dsimp only [StmtSim] at hSimT ⊢
                              rw [RunPrefix.run_eq hRunIz, RunPrefix.run_eq hRunP2, RunPrefix.run_eq hRunJiEq]
                              exact hSimT
                            | cont sThen =>
                              rw [hEvT] at hSimT
                              rcases hSimT with ⟨ht, locT, bT, hRtEq, hLenT, hSpecT, hRunT⟩
                              subst hRtEq; subst hSpecT
                              have hOutT : out = some ht := by
                                cases rElse with
                                | none =>
                                  simp only [pure, Except.pure, Except.ok.injEq] at hChk
                                  exact hChk.symm
                                | some he =>
                                  by_cases hEqB : (ht == he) = true
                                  · simp only [hEqB, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hChk
                                    exact hChk.symm
                                  · simp [hEqB] at hChk
                              dsimp only
                              rw [padHiddenStack_setStateStack]
                              have hRunP2J := jaune_run_at_push2 (s := setStateStack bT (locT ++ below)) hAtP2J hJoinLt
                              have hSufP2J := stepGluePush2_suffix bT (Jaune.Nat.toU256 joinPc) 0
                                locT below (List.replicate below.length 0) (by simp)
                              cases hJp1 : stepGluePush2 (setStateStack bT (locT ++ below)) (Jaune.Nat.toU256 joinPc) with
                              | error e1 =>
                                rw [hJp1] at hRunP2J hSufP2J
                                cases hJp2 : stepGluePush2 (setStateStack bT (locT ++ List.replicate below.length 0)) 0 with
                                | ok _ => rw [hJp2] at hSufP2J; exact False.elim hSufP2J
                                | error e2 =>
                                  rw [hJp2] at hSufP2J; dsimp only [StmtSim]
                                  rw [RunPrefix.run_eq hRunIz, RunPrefix.run_eq hRunP2, RunPrefix.run_eq hRunJiEq, RunPrefix.run_eq hRunT, hRunP2J]; exact hSufP2J
                              | ok sJp1 =>
                                rw [hJp1] at hRunP2J hSufP2J
                                cases hJp2 : stepGluePush2 (setStateStack bT (locT ++ List.replicate below.length 0)) 0 with
                                | error _ => rw [hJp2] at hSufP2J; exact False.elim hSufP2J
                                | ok sJp2 =>
                                  rw [hJp2] at hSufP2J
                                  rcases hSufP2J with ⟨bJp, rfl, rfl⟩
                                  dsimp only
                                  have hRunJ := jaune_run_at_jump (base := bJp) (restStk := locT ++ below)
                                    hAtJmpJoin hJoinLt hAtJoinJd.jumpable
                                  have hSufJ := stepGlueJump_suffix bJp (Jaune.Nat.toU256 joinPc) 0
                                    locT below (List.replicate below.length 0)
                                  simp only [List.cons_append] at hRunP2J hSufJ ⊢
                                  cases hJ1 : stepGlueJump (setStateStack bJp (Jaune.Nat.toU256 joinPc :: (locT ++ below))) with
                                  | error e1 =>
                                    rw [hJ1] at hRunJ hSufJ
                                    cases hJ2 : stepGlueJump (setStateStack bJp (0 :: (locT ++ List.replicate below.length 0))) with
                                    | ok _ => rw [hJ2] at hSufJ; exact False.elim hSufJ
                                    | error e2 =>
                                      rw [hJ2] at hSufJ; dsimp only [StmtSim]
                                      rw [RunPrefix.run_eq hRunIz, RunPrefix.run_eq hRunP2, RunPrefix.run_eq hRunJiEq, RunPrefix.run_eq hRunT, RunPrefix.run_eq hRunP2J, hRunJ]; exact hSufJ
                                  | ok sJ1 =>
                                    rw [hJ1] at hRunJ hSufJ
                                    cases hJ2 : stepGlueJump (setStateStack bJp (0 :: (locT ++ List.replicate below.length 0))) with
                                    | error _ => rw [hJ2] at hSufJ; exact False.elim hSufJ
                                    | ok sJ2 =>
                                      rw [hJ2] at hSufJ
                                      rcases hSufJ with ⟨bJ, rfl, rfl⟩
                                      dsimp only
                                      have hRunJd := jaune_run_at_jumpdest (s := setStateStack bJ (locT ++ below)) hAtJoinJd
                                      have hSufJd := stepGlueJumpdest_suffix bJ locT below (List.replicate below.length 0)
                                      cases hJd1 : stepGlueJumpdest (setStateStack bJ (locT ++ below)) with
                                      | error e1 =>
                                        rw [hJd1] at hRunJd hSufJd
                                        cases hJd2 : stepGlueJumpdest (setStateStack bJ (locT ++ List.replicate below.length 0)) with
                                        | ok _ => rw [hJd2] at hSufJd; exact False.elim hSufJd
                                        | error e2 =>
                                          rw [hJd2] at hSufJd; dsimp only [StmtSim]
                                          rw [RunPrefix.run_eq hRunIz, RunPrefix.run_eq hRunP2, RunPrefix.run_eq hRunJiEq, RunPrefix.run_eq hRunT, RunPrefix.run_eq hRunP2J, RunPrefix.run_eq hRunJ, hRunJd]; exact hSufJd
                                      | ok sJd1 =>
                                        rw [hJd1] at hRunJd hSufJd
                                        cases hJd2 : stepGlueJumpdest (setStateStack bJ (locT ++ List.replicate below.length 0)) with
                                        | error _ => rw [hJd2] at hSufJd; exact False.elim hSufJd
                                        | ok sJd2 =>
                                          rw [hJd2] at hSufJd
                                          rcases hSufJd with ⟨bJoin, rfl, rfl⟩
                                          have hEndPc : joinPc + 1 = basePc + stmtByteSize (.ifNz thenS elseS) := by
                                            simp [joinPc, stmtByteSize, lThen, lElse]; omega
                                          refine ⟨ht, locT, bJoin, hOutT, hLenT,
                                            stripHiddenStack_setStateStack bJoin locT below.length, ?_⟩
                                          refine RunPrefix.trans hRunIz ?_
                                          refine RunPrefix.trans hRunP2 ?_
                                          refine RunPrefix.trans hRunJiEq ?_
                                          refine RunPrefix.trans hRunT ?_
                                          refine RunPrefix.trans hRunP2J ?_
                                          refine RunPrefix.trans hRunJ ?_
                                          refine RunPrefix.trans hRunJd ?_
                                          rw [hEndPc]
                                          exact RunPrefix.refl
                          · -- ELSE branch!
                            simp only [hz, ↓reduceIte] at hRunJiEq ⊢
                            have hRunEJd := jaune_run_at_jumpdest (s := setStateStack bJi (locRest ++ below)) hAtElseJd
                            have hSufEJd := stepGlueJumpdest_suffix bJi locRest below (List.replicate below.length 0)
                            cases hE01 : stepGlueJumpdest (setStateStack bJi (locRest ++ below)) with
                            | error e1 =>
                              rw [hE01] at hRunEJd hSufEJd
                              cases hE02 : stepGlueJumpdest (setStateStack bJi (locRest ++ List.replicate below.length 0)) with
                              | ok _ => rw [hE02] at hSufEJd; exact False.elim hSufEJd
                              | error e2 =>
                                rw [hE02] at hSufEJd; dsimp only [StmtSim]
                                rw [RunPrefix.run_eq hRunIz, RunPrefix.run_eq hRunP2, RunPrefix.run_eq hRunJiEq, hRunEJd]; exact hSufEJd
                            | ok sE01 =>
                              rw [hE01] at hRunEJd hSufEJd
                              cases hE02 : stepGlueJumpdest (setStateStack bJi (locRest ++ List.replicate below.length 0)) with
                              | error _ => rw [hE02] at hSufEJd; exact False.elim hSufEJd
                              | ok sE02 =>
                                rw [hE02] at hSufEJd
                                rcases hSufEJd with ⟨bE0, rfl, rfl⟩
                                dsimp only
                                rw [stripHiddenStack_setStateStack]
                                have hSimE := ihElse (hIn - 1) rElse hChkE (elsePc + 1) hAtElse bE0 locRest below hRestLen
                                cases hEvE : evalStmt fns ctx rank elseS below.length (setStateStack bE0 locRest) with
                                | halt res =>
                                  rw [hEvE] at hSimE
                                  dsimp only [StmtSim] at hSimE ⊢
                                  rw [RunPrefix.run_eq hRunIz, RunPrefix.run_eq hRunP2, RunPrefix.run_eq hRunJiEq, RunPrefix.run_eq hRunEJd]
                                  exact hSimE
                                | cont sE1 =>
                                  rw [hEvE] at hSimE
                                  rcases hSimE with ⟨he, locE, bE1, hReEq, hLenE, hSpecE, hRunE⟩
                                  subst hReEq; subst hSpecE
                                  have hOutE : out = some he := by
                                    cases rThen with
                                    | none =>
                                      simp only [pure, Except.pure, Except.ok.injEq] at hChk
                                      exact hChk.symm
                                    | some ht =>
                                      by_cases hEqB : (ht == he) = true
                                      · simp only [hEqB, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hChk
                                        have hEqN : ht = he := beq_iff_eq.mp hEqB
                                        subst hEqN; exact hChk.symm
                                      · simp [hEqB] at hChk
                                  dsimp only
                                  rw [padHiddenStack_setStateStack]
                                  have hJoinPcEq : elsePc + 1 + lElse = joinPc := by simp [joinPc, elsePc]; omega
                                  have hRunJd := jaune_run_at_jumpdest (s := setStateStack bE1 (locE ++ below)) hAtJoinJd
                                  have hSufJd := stepGlueJumpdest_suffix bE1 locE below (List.replicate below.length 0)
                                  cases hJd1 : stepGlueJumpdest (setStateStack bE1 (locE ++ below)) with
                                  | error e1 =>
                                    rw [hJd1] at hRunJd hSufJd
                                    cases hJd2 : stepGlueJumpdest (setStateStack bE1 (locE ++ List.replicate below.length 0)) with
                                    | ok _ => rw [hJd2] at hSufJd; exact False.elim hSufJd
                                    | error e2 =>
                                      rw [hJd2] at hSufJd; dsimp only [StmtSim]
                                      rw [RunPrefix.run_eq hRunIz, RunPrefix.run_eq hRunP2, RunPrefix.run_eq hRunJiEq, RunPrefix.run_eq hRunEJd, RunPrefix.run_eq hRunE, hJoinPcEq, hRunJd]; exact hSufJd
                                  | ok sJd1 =>
                                    rw [hJd1] at hRunJd hSufJd
                                    cases hJd2 : stepGlueJumpdest (setStateStack bE1 (locE ++ List.replicate below.length 0)) with
                                    | error _ => rw [hJd2] at hSufJd; exact False.elim hSufJd
                                    | ok sJd2 =>
                                      rw [hJd2] at hSufJd
                                      rcases hSufJd with ⟨bJoin, rfl, rfl⟩
                                      have hEndPc : joinPc + 1 = basePc + stmtByteSize (.ifNz thenS elseS) := by
                                        simp [joinPc, stmtByteSize, lThen, lElse]; omega
                                      refine ⟨he, locE, bJoin, hOutE, hLenE,
                                        stripHiddenStack_setStateStack bJoin locE below.length, ?_⟩
                                      refine RunPrefix.trans hRunIz ?_
                                      refine RunPrefix.trans hRunP2 ?_
                                      refine RunPrefix.trans hRunJiEq ?_
                                      refine RunPrefix.trans hRunEJd ?_
                                      refine RunPrefix.trans hRunE ?_
                                      rw [hJoinPcEq]
                                      refine RunPrefix.trans hRunJd ?_
                                      rw [hEndPc]
                                      exact RunPrefix.refl
    | whileNz condS bodyS ihCond ihBody =>
      intro hIn out hChk basePc hAt base loc below hLoc
      unfold checkStmtStack at hChk
      simp only [bind, Except.bind] at hChk
      cases hChkC : checkStmtStack rank condS hIn with
      | error _ => rw [hChkC] at hChk; cases hChk
      | ok optC =>
        rw [hChkC] at hChk
        cases optC with
        | none => cases hChk
        | some hCond =>
          dsimp only at hChk
          by_cases hCNe : (hCond != hIn + 1) = true
          · simp only [hCNe, ↓reduceIte] at hChk; cases hChk
          · simp only [hCNe, Bool.false_eq_true, ↓reduceIte] at hChk
            have hCondEq : hCond = hIn + 1 := by
              have : ¬ (hCond != hIn + 1) = true := hCNe
              simpa [bne_iff_ne] using this
            subst hCondEq
            cases hChkB : checkStmtStack rank bodyS hIn with
            | error _ => rw [hChkB] at hChk; cases hChk
            | ok optB =>
              rw [hChkB] at hChk
              have hBodyOk : (optB = none ∨ optB = some hIn) ∧ out = some hIn := by
                cases optB with
                | none =>
                  simp only [pure, Except.pure, Except.ok.injEq] at hChk
                  exact ⟨Or.inl rfl, hChk.symm⟩
                | some hb =>
                  by_cases hEq : (hb == hIn) = true
                  · simp only [hEq, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hChk
                    exact ⟨Or.inr (by rw [beq_iff_eq.mp hEq]), hChk.symm⟩
                  · simp [hEq] at hChk
              rcases hBodyOk with ⟨hOptB, hOutEq⟩
              let lCond := stmtByteSize condS
              let lBody := stmtByteSize bodyS
              let exitPc := basePc + 10 + lCond + lBody
              have hWfC := wfCode_emitStmt_of_check (fnOffsets := fnOffsets) hChkC (basePc + 1)
              have hWfB := wfCode_emitStmt_of_check (fnOffsets := fnOffsets) hChkB (basePc + 6 + lCond)
              have hCap := hAt.offset_lt_65536
              have hLenW : (emitStmt fnOffsets (.whileNz condS bodyS) basePc).length = 11 + lCond + lBody :=
                emitStmt_length fnOffsets (.whileNz condS bodyS) basePc
              have hLoopLt : basePc < 65536 := by omega
              have hExitLt : exitPc < 65536 := by omega
              have hAtFull : CodeAt ctx.code basePc
                  ([0x5b] ++ (emitStmt fnOffsets condS (basePc + 1) ++
                    ([0x15] ++ (encodePush2 exitPc ++ ([0x57] ++ (emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++
                      (encodePush2 basePc ++ ([0x56] ++ [0x5b])))))))) := by
                simpa [emitStmt, List.append_assoc] using hAt
              have hWfJmpBack : wfCode ([0x56] ++ [0x5b]) = true := rfl
              have hWfP2BackTail : wfCode (encodePush2 basePc ++ ([0x56] ++ [0x5b])) = true :=
                wfCode_append (encodePush2_wfCode _) hWfJmpBack
              have hWfBodyTail : wfCode (emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++ (encodePush2 basePc ++ ([0x56] ++ [0x5b]))) = true :=
                wfCode_append hWfB hWfP2BackTail
              have hWfJiTail : wfCode ([0x57] ++ (emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++ (encodePush2 basePc ++ ([0x56] ++ [0x5b])))) = true :=
                wfCode_append rfl hWfBodyTail
              have hWfP2ExTail : wfCode (encodePush2 exitPc ++ ([0x57] ++ (emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++ (encodePush2 basePc ++ ([0x56] ++ [0x5b]))))) = true :=
                wfCode_append (encodePush2_wfCode _) hWfJiTail
              have hWfIzTail : wfCode ([0x15] ++ (encodePush2 exitPc ++ ([0x57] ++ (emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++ (encodePush2 basePc ++ ([0x56] ++ [0x5b])))))) = true :=
                wfCode_append rfl hWfP2ExTail
              have hWfCondTail : wfCode (emitStmt fnOffsets condS (basePc + 1) ++ ([0x15] ++ (encodePush2 exitPc ++ ([0x57] ++ (emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++ (encodePush2 basePc ++ ([0x56] ++ [0x5b]))))))) = true :=
                wfCode_append hWfC hWfIzTail
              have hAtLoopJd : CodeAt ctx.code basePc ([0x5b] ++ (emitStmt fnOffsets condS (basePc + 1) ++
                  ([0x15] ++ (encodePush2 exitPc ++ ([0x57] ++ (emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++
                    (encodePush2 basePc ++ ([0x56] ++ [0x5b])))))))) := hAtFull
              have hAtCondTail : CodeAt ctx.code (basePc + 1) (emitStmt fnOffsets condS (basePc + 1) ++
                  ([0x15] ++ (encodePush2 exitPc ++ ([0x57] ++ (emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++
                    (encodePush2 basePc ++ ([0x56] ++ [0x5b]))))))) :=
                hAtFull.right rfl hWfCondTail
              have hAtCond : CodeAt ctx.code (basePc + 1) (emitStmt fnOffsets condS (basePc + 1)) :=
                hAtCondTail.left hWfC
              have hAtIz : CodeAt ctx.code (basePc + 1 + lCond) ([0x15] ++ (encodePush2 exitPc ++
                  ([0x57] ++ (emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++ (encodePush2 basePc ++ ([0x56] ++ [0x5b])))))) := by
                have h := hAtCondTail.right hWfC hWfIzTail
                simpa [lCond, emitStmt_length] using h
              have hAtP2Ex : CodeAt ctx.code (basePc + 2 + lCond) (encodePush2 exitPc ++
                  ([0x57] ++ (emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++ (encodePush2 basePc ++ ([0x56] ++ [0x5b]))))) := by
                have h := hAtIz.right rfl hWfP2ExTail
                have hPcEq : basePc + 1 + lCond + 1 = basePc + 2 + lCond := by omega
                simpa [hPcEq] using h
              have hAtJi : CodeAt ctx.code (basePc + 5 + lCond) ([0x57] ++
                  (emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++ (encodePush2 basePc ++ ([0x56] ++ [0x5b])))) := by
                have h := hAtP2Ex.right (encodePush2_wfCode _) hWfJiTail
                have hPcEq : basePc + 2 + lCond + (encodePush2 exitPc).length = basePc + 5 + lCond := by
                  simp [encodePush2_length]; omega
                simpa [hPcEq] using h
              have hAtBodyTail : CodeAt ctx.code (basePc + 6 + lCond)
                  (emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++ (encodePush2 basePc ++ ([0x56] ++ [0x5b]))) := by
                have h := hAtJi.right rfl hWfBodyTail
                have hPcEq : basePc + 5 + lCond + 1 = basePc + 6 + lCond := by omega
                simpa [hPcEq] using h
              have hAtBody : CodeAt ctx.code (basePc + 6 + lCond) (emitStmt fnOffsets bodyS (basePc + 6 + lCond)) :=
                hAtBodyTail.left hWfB
              have hAtP2Back : CodeAt ctx.code (basePc + 6 + lCond + lBody) (encodePush2 basePc ++ ([0x56] ++ [0x5b])) := by
                have h := hAtBodyTail.right hWfB hWfP2BackTail
                simpa [lBody, emitStmt_length] using h
              have hAtJmpBack : CodeAt ctx.code (basePc + 9 + lCond + lBody) ([0x56] ++ [0x5b]) := by
                have h := hAtP2Back.right (encodePush2_wfCode _) hWfJmpBack
                have hPcEq : basePc + 6 + lCond + lBody + (encodePush2 basePc).length = basePc + 9 + lCond + lBody := by
                  simp [encodePush2_length]; omega
                simpa [hPcEq] using h
              have hAtExitJd : CodeAt ctx.code exitPc [0x5b] := by
                have h := hAtJmpBack.right rfl rfl
                have hPcEq : basePc + 9 + lCond + lBody + 1 = exitPc := by simp [exitPc]; omega
                simpa [hPcEq] using h
              -- Induct on loop fuel!
              have hLoop : ∀ (fuel : Nat) (b0 : Jaune.Frame.State) (loc0 : List Jaune.U256),
                  loc0.length = hIn → b0.machine.gasMeasure < fuel →
                  StmtSim ctx basePc (stmtByteSize (.whileNz condS bodyS)) out below
                    (setStateStack b0 (loc0 ++ below))
                    (evalWhileLoop ctx
                      (evalStmt fns ctx rank condS below.length)
                      (evalStmt fns ctx rank bodyS below.length)
                      below.length fuel (setStateStack b0 loc0)) := by
                intro fuel
                induction fuel with
                | zero => intro b0 _ _ hLt; exact absurd hLt (Nat.not_lt_zero _)
                | succ fuel ihFuel =>
                  intro b0 loc0 hLoc0 hGas0
                  unfold evalWhileLoop
                  rw [padHiddenStack_setStateStack]
                  have hRunJd := jaune_run_at_jumpdest (s := setStateStack b0 (loc0 ++ below)) hAtLoopJd
                  have hSufJd := stepGlueJumpdest_suffix b0 loc0 below (List.replicate below.length 0)
                  cases hJd1 : stepGlueJumpdest (setStateStack b0 (loc0 ++ below)) with
                  | error e1 =>
                    rw [hJd1] at hRunJd hSufJd
                    cases hJd2 : stepGlueJumpdest (setStateStack b0 (loc0 ++ List.replicate below.length 0)) with
                    | ok _ => rw [hJd2] at hSufJd; exact False.elim hSufJd
                    | error e2 => rw [hJd2] at hSufJd; dsimp only [StmtSim]; rw [hRunJd]; exact hSufJd
                  | ok sJd1 =>
                    rw [hJd1] at hRunJd hSufJd
                    cases hJd2 : stepGlueJumpdest (setStateStack b0 (loc0 ++ List.replicate below.length 0)) with
                    | error _ => rw [hJd2] at hSufJd; exact False.elim hSufJd
                    | ok sJd2 =>
                      rw [hJd2] at hSufJd
                      have g1 := stepGlueJumpdest_gasMeasure hJd2
                      rcases hSufJd with ⟨bJd, rfl, rfl⟩
                      dsimp only
                      rw [stripHiddenStack_setStateStack]
                      have hSimC := ihCond hIn (some (hIn + 1)) hChkC (basePc + 1) hAtCond bJd loc0 below hLoc0
                      cases hEvC : evalStmt fns ctx rank condS below.length (setStateStack bJd loc0) with
                      | halt res =>
                        rw [hEvC] at hSimC; dsimp only [StmtSim] at hSimC ⊢; rw [RunPrefix.run_eq hRunJd]; exact hSimC
                      | cont sC =>
                        rw [hEvC] at hSimC
                        have g2 := evalStmt_gasMeasure_le fns ctx rank condS below.length _ _ hEvC
                        rcases hSimC with ⟨hcOut, locC, bC, hCEq, hLenC, hSpecC, hRunC⟩
                        injection hCEq with hCEq; subst hCEq; subst hSpecC
                        dsimp only
                        cases locC with
                        | nil => simp at hLenC
                        | cons cw locCRest =>
                          have hCRestLen : locCRest.length = hIn := by simp at hLenC; omega
                          rw [padHiddenStack_setStateStack]
                          have hRunIz := jaune_run_at_iszero (s := setStateStack bC ((cw :: locCRest) ++ below)) hAtIz
                          have hSufIz := stepGlueIszero_suffix ctx bC cw locCRest below
                            (List.replicate below.length 0) (by simp)
                          cases hIz1 : stepGlueIszero ctx (setStateStack bC ((cw :: locCRest) ++ below)) with
                          | error e1 =>
                            rw [hIz1] at hRunIz hSufIz
                            cases hIz2 : stepGlueIszero ctx (setStateStack bC ((cw :: locCRest) ++ List.replicate below.length 0)) with
                            | ok _ => rw [hIz2] at hSufIz; exact False.elim hSufIz
                            | error e2 =>
                              rw [hIz2] at hSufIz; dsimp only [StmtSim]
                              rw [RunPrefix.run_eq hRunJd, RunPrefix.run_eq hRunC, hRunIz]; exact hSufIz
                          | ok sIz1 =>
                            rw [hIz1] at hRunIz hSufIz
                            cases hIz2 : stepGlueIszero ctx (setStateStack bC ((cw :: locCRest) ++ List.replicate below.length 0)) with
                            | error _ => rw [hIz2] at hSufIz; exact False.elim hSufIz
                            | ok sIz2 =>
                              rw [hIz2] at hSufIz
                              have g3 := stepGlueIszero_gasMeasure hIz2
                              rcases hSufIz with ⟨bIz, rfl, rfl⟩
                              dsimp only
                              have hRunP2 := jaune_run_at_push2 (s := setStateStack bIz ((Jaune.U256.eqCheck cw 0 :: locCRest) ++ below))
                                hAtP2Ex hExitLt
                              have hSufP2 := stepGluePush2_suffix bIz (Jaune.Nat.toU256 exitPc) 0
                                (Jaune.U256.eqCheck cw 0 :: locCRest) below (List.replicate below.length 0) (by simp)
                              have hPcP2 : basePc + 1 + lCond + 1 = basePc + 2 + lCond := by omega
                              cases hP21 : stepGluePush2 (setStateStack bIz ((Jaune.U256.eqCheck cw 0 :: locCRest) ++ below)) (Jaune.Nat.toU256 exitPc) with
                              | error e1 =>
                                rw [hP21] at hRunP2 hSufP2
                                cases hP22 : stepGluePush2 (setStateStack bIz ((Jaune.U256.eqCheck cw 0 :: locCRest) ++ List.replicate below.length 0)) 0 with
                                | ok _ => rw [hP22] at hSufP2; exact False.elim hSufP2
                                | error e2 =>
                                  rw [hP22] at hSufP2; dsimp only [StmtSim]
                                  rw [RunPrefix.run_eq hRunJd, RunPrefix.run_eq hRunC, RunPrefix.run_eq hRunIz, hPcP2, hRunP2]; exact hSufP2
                              | ok sP21 =>
                                rw [hP21] at hRunP2 hSufP2
                                cases hP22 : stepGluePush2 (setStateStack bIz ((Jaune.U256.eqCheck cw 0 :: locCRest) ++ List.replicate below.length 0)) 0 with
                                | error _ => rw [hP22] at hSufP2; exact False.elim hSufP2
                                | ok sP22 =>
                                  rw [hP22] at hSufP2
                                  have g4 := stepGluePush2_gasMeasure hP22
                                  rcases hSufP2 with ⟨bP2, rfl, rfl⟩
                                  dsimp only
                                  have hRunJi := jaune_run_at_jumpi (base := bP2) (cond := Jaune.U256.eqCheck cw 0)
                                    (restStk := locCRest ++ below) hAtJi hExitLt hAtExitJd.jumpable
                                  have hSufJi := stepGlueJumpi_suffix bP2 (Jaune.Nat.toU256 exitPc) 0
                                    (Jaune.U256.eqCheck cw 0) locCRest below (List.replicate below.length 0)
                                  simp only [List.cons_append] at hRunC hRunIz hRunP2 hSufJi ⊢
                                  have hPcJi : basePc + 2 + lCond + 3 = basePc + 5 + lCond := by omega
                                  cases hJi1 : stepGlueJumpi (setStateStack bP2 (Jaune.Nat.toU256 exitPc :: Jaune.U256.eqCheck cw 0 :: (locCRest ++ below))) with
                                  | error e1 =>
                                    rw [hJi1] at hRunJi hSufJi
                                    cases hJi2 : stepGlueJumpi (setStateStack bP2 (0 :: Jaune.U256.eqCheck cw 0 :: (locCRest ++ List.replicate below.length 0))) with
                                    | ok _ => rw [hJi2] at hSufJi; exact False.elim hSufJi
                                    | error e2 =>
                                      rw [hJi2] at hSufJi; dsimp only [StmtSim]
                                      rw [RunPrefix.run_eq hRunJd, RunPrefix.run_eq hRunC, RunPrefix.run_eq hRunIz, hPcP2, RunPrefix.run_eq hRunP2, hPcJi, hRunJi]; exact hSufJi
                                  | ok pair1 =>
                                    rcases pair1 with ⟨c1, sJi1⟩
                                    rw [hJi1] at hRunJi hSufJi
                                    cases hJi2 : stepGlueJumpi (setStateStack bP2 (0 :: Jaune.U256.eqCheck cw 0 :: (locCRest ++ List.replicate below.length 0))) with
                                    | error _ => rw [hJi2] at hSufJi; exact False.elim hSufJi
                                    | ok pair2 =>
                                      rcases pair2 with ⟨c2, sJi2⟩
                                      rw [hJi2] at hSufJi
                                      have g5 := stepGlueJumpi_gasMeasure hJi2
                                      rcases hSufJi with ⟨rfl, rfl, bJi, rfl, rfl⟩
                                      rcases hRunJi with ⟨_, hRunJiEq⟩
                                      dsimp only
                                      by_cases hz : Jaune.U256.eqCheck cw 0 = 0
                                      · -- Loop body executes!
                                        simp only [hz, ↓reduceIte] at hRunIz hRunP2 hRunJiEq ⊢
                                        rw [stripHiddenStack_setStateStack]
                                        have hPcB : basePc + 5 + lCond + 1 = basePc + 6 + lCond := by omega
                                        have hSimB := ihBody hIn optB hChkB (basePc + 6 + lCond) hAtBody bJi locCRest below hCRestLen
                                        cases hEvB : evalStmt fns ctx rank bodyS below.length (setStateStack bJi locCRest) with
                                        | halt res =>
                                          rw [hEvB] at hSimB; dsimp only [StmtSim] at hSimB ⊢
                                          rw [RunPrefix.run_eq hRunJd, RunPrefix.run_eq hRunC, RunPrefix.run_eq hRunIz, hPcP2, RunPrefix.run_eq hRunP2, hPcJi, RunPrefix.run_eq hRunJiEq, hPcB]; exact hSimB
                                        | cont sAfter =>
                                          rw [hEvB] at hSimB
                                          have g6 := evalStmt_gasMeasure_le fns ctx rank bodyS below.length _ _ hEvB
                                          rcases hSimB with ⟨hbOut, locB, bAfter, hOptBEq, hLenB, hSpecB, hRunB⟩
                                          subst hSpecB
                                          have hHbEq : hbOut = hIn := by
                                            rcases hOptB with hN | hS
                                            · rw [hN] at hOptBEq; cases hOptBEq
                                            · rw [hS] at hOptBEq; exact Option.some.inj hOptBEq.symm
                                          subst hHbEq
                                          dsimp only
                                          rw [padHiddenStack_setStateStack]
                                          have hRunBP2 := jaune_run_at_push2 (s := setStateStack bAfter (locB ++ below))
                                            hAtP2Back hLoopLt
                                          have hSufBP2 := stepGluePush2_suffix bAfter (Jaune.Nat.toU256 basePc) 0
                                            locB below (List.replicate below.length 0) (by simp)
                                          cases hBp1 : stepGluePush2 (setStateStack bAfter (locB ++ below)) (Jaune.Nat.toU256 basePc) with
                                          | error e1 =>
                                            rw [hBp1] at hRunBP2 hSufBP2
                                            cases hBp2 : stepGluePush2 (setStateStack bAfter (locB ++ List.replicate below.length 0)) 0 with
                                            | ok _ => rw [hBp2] at hSufBP2; exact False.elim hSufBP2
                                            | error e2 =>
                                              rw [hBp2] at hSufBP2; dsimp only [StmtSim]
                                              rw [RunPrefix.run_eq hRunJd, RunPrefix.run_eq hRunC, RunPrefix.run_eq hRunIz, hPcP2, RunPrefix.run_eq hRunP2, hPcJi, RunPrefix.run_eq hRunJiEq, hPcB, RunPrefix.run_eq hRunB, hRunBP2]
                                              exact hSufBP2
                                          | ok sBp1 =>
                                            rw [hBp1] at hRunBP2 hSufBP2
                                            cases hBp2 : stepGluePush2 (setStateStack bAfter (locB ++ List.replicate below.length 0)) 0 with
                                            | error _ => rw [hBp2] at hSufBP2; exact False.elim hSufBP2
                                            | ok sBp2 =>
                                              rw [hBp2] at hSufBP2
                                              have g7 := stepGluePush2_gasMeasure hBp2
                                              rcases hSufBP2 with ⟨bBp, rfl, rfl⟩
                                              dsimp only
                                              have hPcBJ : basePc + 6 + lCond + lBody + 3 = basePc + 9 + lCond + lBody := by omega
                                              have hRunBJ := jaune_run_at_jump (base := bBp) (restStk := locB ++ below)
                                                hAtJmpBack hLoopLt hAtLoopJd.jumpable
                                              have hSufBJ := stepGlueJump_suffix bBp (Jaune.Nat.toU256 basePc) 0
                                                locB below (List.replicate below.length 0)
                                              simp only [List.cons_append] at hRunBP2 hSufBJ ⊢
                                              cases hBj1 : stepGlueJump (setStateStack bBp (Jaune.Nat.toU256 basePc :: (locB ++ below))) with
                                              | error e1 =>
                                                rw [hBj1] at hRunBJ hSufBJ
                                                cases hBj2 : stepGlueJump (setStateStack bBp (0 :: (locB ++ List.replicate below.length 0))) with
                                                | ok _ => rw [hBj2] at hSufBJ; exact False.elim hSufBJ
                                                | error e2 =>
                                                  rw [hBj2] at hSufBJ; dsimp only [StmtSim]
                                                  rw [RunPrefix.run_eq hRunJd, RunPrefix.run_eq hRunC, RunPrefix.run_eq hRunIz, hPcP2, RunPrefix.run_eq hRunP2, hPcJi, RunPrefix.run_eq hRunJiEq, hPcB, RunPrefix.run_eq hRunB, RunPrefix.run_eq hRunBP2, hPcBJ, hRunBJ]
                                                  exact hSufBJ
                                              | ok sBj1 =>
                                                rw [hBj1] at hRunBJ hSufBJ
                                                cases hBj2 : stepGlueJump (setStateStack bBp (0 :: (locB ++ List.replicate below.length 0))) with
                                                | error _ => rw [hBj2] at hSufBJ; exact False.elim hSufBJ
                                                | ok sBj2 =>
                                                  rw [hBj2] at hSufBJ
                                                  have g8 := stepGlueJump_gasMeasure hBj2
                                                  rcases hSufBJ with ⟨bBack, rfl, rfl⟩
                                                  dsimp only
                                                  rw [stripHiddenStack_setStateStack]
                                                  simp only [setStateStack_gasMeasure] at g1 g2 g3 g4 g5 g6 g7 g8
                                                  have hRec := ihFuel bBack locB hLenB (by omega)
                                                  cases hEvRec : evalWhileLoop ctx (evalStmt fns ctx rank condS below.length)
                                                      (evalStmt fns ctx rank bodyS below.length) below.length fuel (setStateStack bBack locB) with
                                                  | halt res =>
                                                    rw [hEvRec] at hRec; dsimp only [StmtSim] at hRec ⊢
                                                    rw [RunPrefix.run_eq hRunJd, RunPrefix.run_eq hRunC, RunPrefix.run_eq hRunIz, hPcP2, RunPrefix.run_eq hRunP2, hPcJi, RunPrefix.run_eq hRunJiEq, hPcB, RunPrefix.run_eq hRunB, RunPrefix.run_eq hRunBP2, hPcBJ, RunPrefix.run_eq hRunBJ]
                                                    exact hRec
                                                  | cont sEnd =>
                                                    rw [hEvRec] at hRec
                                                    rcases hRec with ⟨hOut, locEnd, bEnd, hOutE, hLenE, hSpecE, hRunRec⟩
                                                    refine ⟨hOut, locEnd, bEnd, hOutE, hLenE, hSpecE, ?_⟩
                                                    refine RunPrefix.trans hRunJd ?_
                                                    refine RunPrefix.trans hRunC ?_
                                                    refine RunPrefix.trans hRunIz ?_
                                                    rw [hPcP2]
                                                    refine RunPrefix.trans hRunP2 ?_
                                                    rw [hPcJi]
                                                    refine RunPrefix.trans hRunJiEq ?_
                                                    rw [hPcB]
                                                    refine RunPrefix.trans hRunB ?_
                                                    refine RunPrefix.trans hRunBP2 ?_
                                                    rw [hPcBJ]
                                                    refine RunPrefix.trans hRunBJ ?_
                                                    refine RunPrefix.trans hRunRec ?_
                                                    exact RunPrefix.refl
                                      · -- Loop exits to `exitPc`!
                                        simp only [hz, ↓reduceIte] at hRunJiEq ⊢
                                        have hRunEx := jaune_run_at_jumpdest (s := setStateStack bJi (locCRest ++ below)) hAtExitJd
                                        have hSufEx := stepGlueJumpdest_suffix bJi locCRest below (List.replicate below.length 0)
                                        cases hEx1 : stepGlueJumpdest (setStateStack bJi (locCRest ++ below)) with
                                        | error e1 =>
                                          rw [hEx1] at hRunEx hSufEx
                                          cases hEx2 : stepGlueJumpdest (setStateStack bJi (locCRest ++ List.replicate below.length 0)) with
                                          | ok _ => rw [hEx2] at hSufEx; exact False.elim hSufEx
                                          | error e2 =>
                                            rw [hEx2] at hSufEx; dsimp only [StmtSim]
                                            rw [RunPrefix.run_eq hRunJd, RunPrefix.run_eq hRunC, RunPrefix.run_eq hRunIz, hPcP2, RunPrefix.run_eq hRunP2, hPcJi, RunPrefix.run_eq hRunJiEq, hRunEx]; exact hSufEx
                                        | ok sEx1 =>
                                          rw [hEx1] at hRunEx hSufEx
                                          cases hEx2 : stepGlueJumpdest (setStateStack bJi (locCRest ++ List.replicate below.length 0)) with
                                          | error _ => rw [hEx2] at hSufEx; exact False.elim hSufEx
                                          | ok sEx2 =>
                                            rw [hEx2] at hSufEx
                                            rcases hSufEx with ⟨bEx, rfl, rfl⟩
                                            have hEndPc : exitPc + 1 = basePc + stmtByteSize (.whileNz condS bodyS) := by
                                              simp [exitPc, stmtByteSize, lCond, lBody]; omega
                                            refine ⟨hIn, locCRest, bEx, hOutEq, hCRestLen,
                                              stripHiddenStack_setStateStack bEx locCRest below.length, ?_⟩
                                            refine RunPrefix.trans hRunJd ?_
                                            refine RunPrefix.trans hRunC ?_
                                            refine RunPrefix.trans hRunIz ?_
                                            rw [hPcP2]
                                            refine RunPrefix.trans hRunP2 ?_
                                            rw [hPcJi]
                                            refine RunPrefix.trans hRunJiEq ?_
                                            refine RunPrefix.trans hRunEx ?_
                                            rw [hEndPc]
                                            exact RunPrefix.refl
              unfold evalStmt
              exact hLoop ((setStateStack base loc).machine.gasMeasure + 1) base loc hLoc (Nat.lt_succ_self _)
    | callFn idx =>
      intro hIn out hChk basePc hAt base loc below hLoc
      unfold checkStmtStack at hChk
      by_cases hLtRank : idx < rank
      · simp only [hLtRank, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hChk
        subst hChk
        cases rank with
        | zero => exact absurd hLtRank (Nat.not_lt_zero _)
        | succ r =>
          obtain ⟨fn, hGetFn, hFnValid, hFnPcLt, ⟨hAtFn⟩⟩ := hFns idx hLtRank
          let retPc := basePc + 7
          let fnPc := fnOffsets.getD idx 0
          have hCap := hAt.offset_lt_65536
          have hLenCall : (emitStmt fnOffsets (.callFn idx) basePc).length = 8 := rfl
          have hRetLt : retPc < 65536 := by omega
          have hAtCall : CodeAt ctx.code basePc (encodePush2 retPc ++ (encodePush2 fnPc ++ ([0x56] ++ [0x5b]))) := by
            simpa [emitStmt, retPc, fnPc, List.append_assoc] using hAt
          have hAtP2Ret : CodeAt ctx.code basePc (encodePush2 retPc ++ (encodePush2 fnPc ++ ([0x56] ++ [0x5b]))) := hAtCall
          have hAtP2Fn : CodeAt ctx.code (basePc + 3) (encodePush2 fnPc ++ ([0x56] ++ [0x5b])) :=
            hAtCall.right (encodePush2_wfCode _) (wfCode_append (encodePush2_wfCode _) rfl)
          have hAtJmpCall : CodeAt ctx.code (basePc + 6) ([0x56] ++ [0x5b]) := by
            have h := hAtP2Fn.right (encodePush2_wfCode _) rfl
            simpa [encodePush2_length, Nat.add_assoc] using h
          have hAtRetJd : CodeAt ctx.code retPc [0x5b] := by
            have h := hAtJmpCall.right rfl rfl
            have hPcEq : basePc + 6 + 1 = retPc := by simp [retPc]
            simpa [hPcEq] using h
          -- Extract callee body check & code slices
          have hBodyChk : ∃ bOut, checkStmtStack idx fn.body 0 = .ok bOut ∧ (bOut = none ∨ bOut = some 0) := by
            unfold checkFnValid at hFnValid
            simp only [bind, Except.bind] at hFnValid
            cases hC : checkStmtStack idx fn.body 0 with
            | error _ => rw [hC] at hFnValid; cases hFnValid
            | ok o =>
              cases o with
              | none => exact ⟨none, rfl, Or.inl rfl⟩
              | some hO =>
                rw [hC] at hFnValid
                by_cases hz : (hO == 0) = true
                · have hEq0 : hO = 0 := beq_iff_eq.mp hz
                  subst hEq0
                  exact ⟨some 0, rfl, Or.inr rfl⟩
                · simp [hz] at hFnValid
          obtain ⟨bOut, hChkBody, hBOut⟩ := hBodyChk
          have hWfBody := wfCode_emitStmt_of_check (fnOffsets := fnOffsets) hChkBody (fnPc + 1)
          have hAtFnJd : CodeAt ctx.code fnPc ([0x5b] ++ (emitStmt fnOffsets fn.body (fnPc + 1) ++ [0x56])) := by
            simpa [fnPc, List.append_assoc] using hAtFn
          have hAtFnTail : CodeAt ctx.code (fnPc + 1) (emitStmt fnOffsets fn.body (fnPc + 1) ++ [0x56]) :=
            hAtFnJd.right rfl (wfCode_append hWfBody rfl)
          have hAtFnBody : CodeAt ctx.code (fnPc + 1) (emitStmt fnOffsets fn.body (fnPc + 1)) :=
            hAtFnTail.left hWfBody
          have hAtFnJmp : CodeAt ctx.code (fnPc + 1 + stmtByteSize fn.body) [0x56] := by
            have h := hAtFnTail.right hWfBody rfl
            simpa [emitStmt_length] using h
          -- Step PUSH2 retPc -> PUSH2 fnPc -> JUMP -> JUMPDEST(fnPc) -> body -> JUMP(retPc) -> JUMPDEST(retPc)!
          unfold evalStmt
          simp only [hLtRank, ↓reduceIte, hGetFn, padHiddenStack_setStateStack, setStateStack_stack]
          have hRun1 := jaune_run_at_push2 (s := setStateStack base (loc ++ below)) hAtP2Ret hRetLt
          have hSuf1 := stepGluePush2_suffix base (Jaune.Nat.toU256 retPc) 0 loc below
            (List.replicate below.length 0) (by simp)
          cases hp1a : stepGluePush2 (setStateStack base (loc ++ below)) (Jaune.Nat.toU256 retPc) with
          | error e1 =>
            rw [hp1a] at hRun1 hSuf1
            cases hp1b : stepGluePush2 (setStateStack base (loc ++ List.replicate below.length 0)) 0 with
            | ok _ => rw [hp1b] at hSuf1; exact False.elim hSuf1
            | error e2 => rw [hp1b] at hSuf1; dsimp only [StmtSim]; rw [hRun1]; exact hSuf1
          | ok s1a =>
            rw [hp1a] at hRun1 hSuf1
            cases hp1b : stepGluePush2 (setStateStack base (loc ++ List.replicate below.length 0)) 0 with
            | error _ => rw [hp1b] at hSuf1; exact False.elim hSuf1
            | ok s1b =>
              rw [hp1b] at hSuf1
              rcases hSuf1 with ⟨b1, rfl, rfl⟩
              dsimp only
              have hRun2 := jaune_run_at_push2 (s := setStateStack b1 (Jaune.Nat.toU256 retPc :: (loc ++ below)))
                hAtP2Fn hFnPcLt
              have hSuf2 := stepGluePush2_suffix b1 (Jaune.Nat.toU256 fnPc) 0 []
                (Jaune.Nat.toU256 retPc :: (loc ++ below))
                (0 :: (loc ++ List.replicate below.length 0)) (by simp)
              simp only [List.nil_append, List.cons_append] at hRun1 hSuf2 ⊢
              cases hp2a : stepGluePush2 (setStateStack b1 (Jaune.Nat.toU256 retPc :: (loc ++ below))) (Jaune.Nat.toU256 fnPc) with
              | error e1 =>
                rw [hp2a] at hRun2 hSuf2
                cases hp2b : stepGluePush2 (setStateStack b1 (0 :: (loc ++ List.replicate below.length 0))) 0 with
                | ok _ => rw [hp2b] at hSuf2; exact False.elim hSuf2
                | error e2 => rw [hp2b] at hSuf2; dsimp only [StmtSim]; rw [RunPrefix.run_eq hRun1, hRun2]; exact hSuf2
              | ok s2a =>
                rw [hp2a] at hRun2 hSuf2
                cases hp2b : stepGluePush2 (setStateStack b1 (0 :: (loc ++ List.replicate below.length 0))) 0 with
                | error _ => rw [hp2b] at hSuf2; exact False.elim hSuf2
                | ok s2b =>
                  rw [hp2b] at hSuf2
                  rcases hSuf2 with ⟨b2, rfl, rfl⟩
                  dsimp only
                  have hPc6 : basePc + 3 + 3 = basePc + 6 := by omega
                  rw [hPc6] at hRun2
                  have hRun3 := jaune_run_at_jump (base := b2) (restStk := Jaune.Nat.toU256 retPc :: (loc ++ below))
                    hAtJmpCall hFnPcLt hAtFnJd.jumpable
                  have hSuf3 := stepGlueJump_suffix b2 (Jaune.Nat.toU256 fnPc) 0 []
                    (Jaune.Nat.toU256 retPc :: (loc ++ below))
                    (0 :: (loc ++ List.replicate below.length 0))
                  simp only [List.nil_append, List.cons_append] at hSuf3
                  cases hj3a : stepGlueJump (setStateStack b2 (Jaune.Nat.toU256 fnPc :: Jaune.Nat.toU256 retPc :: (loc ++ below))) with
                  | error e1 =>
                    rw [hj3a] at hRun3 hSuf3
                    cases hj3b : stepGlueJump (setStateStack b2 (0 :: 0 :: (loc ++ List.replicate below.length 0))) with
                    | ok _ => rw [hj3b] at hSuf3; exact False.elim hSuf3
                    | error e2 => rw [hj3b] at hSuf3; dsimp only [StmtSim]; rw [RunPrefix.run_eq hRun1, RunPrefix.run_eq hRun2, hRun3]; exact hSuf3
                  | ok s3a =>
                    rw [hj3a] at hRun3 hSuf3
                    cases hj3b : stepGlueJump (setStateStack b2 (0 :: 0 :: (loc ++ List.replicate below.length 0))) with
                    | error _ => rw [hj3b] at hSuf3; exact False.elim hSuf3
                    | ok s3b =>
                      rw [hj3b] at hSuf3
                      rcases hSuf3 with ⟨b3, rfl, rfl⟩
                      dsimp only
                      have hRun4 := jaune_run_at_jumpdest (s := setStateStack b3 (Jaune.Nat.toU256 retPc :: (loc ++ below))) hAtFnJd
                      change match stepGlueJumpdest (setStateStack b3 (Jaune.Nat.toU256 retPc :: (loc ++ below))) with
                        | .error e => Jaune.Frame.run ⟨fnOffsets.getD idx 0, ctx, setStateStack b3 (Jaune.Nat.toU256 retPc :: (loc ++ below))⟩ = .ok e
                        | .ok s' => RunPrefix ⟨fnOffsets.getD idx 0, ctx, setStateStack b3 (Jaune.Nat.toU256 retPc :: (loc ++ below))⟩
                            ⟨fnPc + 1, ctx, s'⟩ at hRun4
                      have hSuf4 := stepGlueJumpdest_suffix b3 []
                        (Jaune.Nat.toU256 retPc :: (loc ++ below))
                        (0 :: (loc ++ List.replicate below.length 0))
                      simp only [List.nil_append] at hRun3 hSuf4 ⊢
                      cases hjd4a : stepGlueJumpdest (setStateStack b3 (Jaune.Nat.toU256 retPc :: (loc ++ below))) with
                      | error e1 =>
                        rw [hjd4a] at hRun4 hSuf4
                        cases hjd4b : stepGlueJumpdest (setStateStack b3 (0 :: (loc ++ List.replicate below.length 0))) with
                        | ok _ => rw [hjd4b] at hSuf4; exact False.elim hSuf4
                        | error e2 => rw [hjd4b] at hSuf4; dsimp only [StmtSim]; rw [RunPrefix.run_eq hRun1, RunPrefix.run_eq hRun2, RunPrefix.run_eq hRun3, hRun4]; exact hSuf4
                      | ok s4a =>
                        rw [hjd4a] at hRun4 hSuf4
                        cases hjd4b : stepGlueJumpdest (setStateStack b3 (0 :: (loc ++ List.replicate below.length 0))) with
                        | error _ => rw [hjd4b] at hSuf4; exact False.elim hSuf4
                        | ok s4b =>
                          rw [hjd4b] at hSuf4
                          rcases hSuf4 with ⟨b4, rfl, rfl⟩
                          simp only [List.nil_append] at hRun4
                          dsimp only
                          let belowCallee := Jaune.Nat.toU256 retPc :: (loc ++ below)
                          have hCalleeLen : belowCallee.length = below.length + 1 + loc.length := by
                            simp only [belowCallee, List.length_cons, List.length_append]; omega
                          have hSimBody := ihRank idx hLtRank (hFns.mono (Nat.le_of_lt hLtRank))
                            fn.body 0 bOut hChkBody (fnPc + 1) hAtFnBody b4 [] belowCallee rfl
                          rw [hCalleeLen] at hSimBody
                          simp only [setStateStack_setStateStack]
                          cases hEvB : evalStmt fns ctx idx fn.body (below.length + 1 + loc.length) (setStateStack b4 []) with
                          | halt res =>
                            rw [hEvB] at hSimBody; dsimp only [StmtSim] at hSimBody ⊢
                            rw [RunPrefix.run_eq hRun1, RunPrefix.run_eq hRun2, RunPrefix.run_eq hRun3, RunPrefix.run_eq hRun4]
                            exact hSimBody
                          | cont sRet =>
                            rw [hEvB] at hSimBody
                            rcases hSimBody with ⟨hBRes, locRet, bRet, hBResEq, hLenRet, hSpecRet, hRunBody⟩
                            subst hSpecRet
                            have hRetZero : hBRes = 0 := by
                              rcases hBOut with hN | hS
                              · rw [hN] at hBResEq; cases hBResEq
                              · rw [hS] at hBResEq; exact Option.some.inj hBResEq.symm
                            subst hRetZero
                            have hLocRetNil : locRet = [] := List.eq_nil_of_length_eq_zero hLenRet
                            subst hLocRetNil
                            simp only [List.nil_append, belowCallee] at hRunBody
                            dsimp only
                            rw [padHiddenStack_setStateStack]
                            have hRepSplit : List.replicate (below.length + 1 + loc.length) (0 : Jaune.U256) =
                                0 :: List.replicate (below.length + loc.length) 0 := by
                              have hEqN : below.length + 1 + loc.length = (below.length + loc.length) + 1 := by omega
                              rw [hEqN, List.replicate_succ]
                            simp only [List.nil_append, hRepSplit]
                            have hRun5 := jaune_run_at_jump (base := bRet) (restStk := loc ++ below)
                              hAtFnJmp hRetLt hAtRetJd.jumpable
                            have hSuf5 := stepGlueJump_suffix bRet (Jaune.Nat.toU256 retPc) 0 []
                              (loc ++ below) (List.replicate (below.length + loc.length) 0)
                            simp only [List.nil_append, List.cons_append] at hSuf5
                            cases hj5a : stepGlueJump (setStateStack bRet (Jaune.Nat.toU256 retPc :: (loc ++ below))) with
                            | error e1 =>
                              rw [hj5a] at hRun5 hSuf5
                              cases hj5b : stepGlueJump (setStateStack bRet (0 :: List.replicate (below.length + loc.length) 0)) with
                              | ok _ => rw [hj5b] at hSuf5; exact False.elim hSuf5
                              | error e2 =>
                                rw [hj5b] at hSuf5; dsimp only [StmtSim]
                                rw [RunPrefix.run_eq hRun1, RunPrefix.run_eq hRun2, RunPrefix.run_eq hRun3, RunPrefix.run_eq hRun4, RunPrefix.run_eq hRunBody, hRun5]; exact hSuf5
                            | ok s5a =>
                              rw [hj5a] at hRun5 hSuf5
                              cases hj5b : stepGlueJump (setStateStack bRet (0 :: List.replicate (below.length + loc.length) 0)) with
                              | error _ => rw [hj5b] at hSuf5; exact False.elim hSuf5
                              | ok s5b =>
                                rw [hj5b] at hSuf5
                                rcases hSuf5 with ⟨b5, rfl, rfl⟩
                                simp only [List.nil_append] at hRun5
                                dsimp only
                                have hRun6 := jaune_run_at_jumpdest (s := setStateStack b5 (loc ++ below)) hAtRetJd
                                have hSuf6 := stepGlueJumpdest_suffix b5 []
                                  (loc ++ below) (List.replicate (below.length + loc.length) 0)
                                simp only [List.nil_append] at hSuf6 ⊢
                                cases hjd6a : stepGlueJumpdest (setStateStack b5 (loc ++ below)) with
                                | error e1 =>
                                  rw [hjd6a] at hRun6 hSuf6
                                  cases hjd6b : stepGlueJumpdest (setStateStack b5 (List.replicate (below.length + loc.length) 0)) with
                                  | ok _ => rw [hjd6b] at hSuf6; exact False.elim hSuf6
                                  | error e2 =>
                                    rw [hjd6b] at hSuf6; dsimp only [StmtSim]
                                    rw [RunPrefix.run_eq hRun1, RunPrefix.run_eq hRun2, RunPrefix.run_eq hRun3, RunPrefix.run_eq hRun4, RunPrefix.run_eq hRunBody, RunPrefix.run_eq hRun5, hRun6]; exact hSuf6
                                | ok s6a =>
                                  rw [hjd6a] at hRun6 hSuf6
                                  cases hjd6b : stepGlueJumpdest (setStateStack b5 (List.replicate (below.length + loc.length) 0)) with
                                  | error _ => rw [hjd6b] at hSuf6; exact False.elim hSuf6
                                  | ok s6b =>
                                    rw [hjd6b] at hSuf6
                                    rcases hSuf6 with ⟨b6, rfl, rfl⟩
                                    dsimp only [StmtSim]
                                    refine ⟨hIn, loc, b6, rfl, hLoc, rfl, ?_⟩
                                    refine RunPrefix.trans hRun1 ?_
                                    refine RunPrefix.trans hRun2 ?_
                                    refine RunPrefix.trans hRun3 ?_
                                    refine RunPrefix.trans hRun4 ?_
                                    refine RunPrefix.trans hRunBody ?_
                                    refine RunPrefix.trans hRun5 ?_
                                    refine RunPrefix.trans hRun6 ?_
                                    exact RunPrefix.refl

      · simp [hLtRank] at hChk

/-! ## 3. Programs -/

/-- **Raw Exit Compiler Soundness Against `emberian/jaune`:**
    Running the compiled bytecode from `pc = 0` inside `Jaune.Frame.run` produces an observably
    equivalent exit to `EvmProg.eval` (exact fault/halt/revert/finish tag, output bytes, gasLeft,
    stateGas, returnData, world, substate, and EIP-7928 trail). -/
theorem evmCompile_sound_jaune_exit (prog : EvmProg) (code : ByteArray)
    (hComp : prog.compile = .ok code) (ctx : Jaune.CallContext)
    (hCode : ctx.code = code) (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) := by
  have hMainChk : ∃ mainOut, checkStmtStack prog.fns.size prog.main 0 = .ok mainOut := by
    unfold EvmProg.compile checkProgValid at hComp
    simp only [bind, Except.bind] at hComp
    cases hF : checkFnsAux prog.fns prog.fns.size with
    | error _ => rw [hF] at hComp; cases hComp
    | ok _ =>
      rw [hF] at hComp
      cases hM : checkStmtStack prog.fns.size prog.main 0 with
      | error _ => rw [hM] at hComp; cases hComp
      | ok o => exact ⟨o, rfl⟩
  obtain ⟨mainOut, hChkMain⟩ := hMainChk
  obtain ⟨hFns, ⟨hMainStopAt⟩⟩ := fnsAt_of_compile hComp
  rw [← hCode] at hFns hMainStopAt
  let fnOffsets := computeFnOffsets (stmtByteSize prog.main + 1) prog.fns
  have hWfMain := wfCode_emitStmt_of_check (fnOffsets := fnOffsets) hChkMain 0
  have hMainAt : CodeAt ctx.code 0 (emitStmt fnOffsets prog.main 0) := hMainStopAt.left hWfMain
  have hStopAt : CodeAt ctx.code (stmtByteSize prog.main) [0x00] := by
    have h := hMainStopAt.right hWfMain rfl
    simpa [emitStmt_length] using h
  have hSim := emitStmt_correct_jaune prog.fns fnOffsets ctx prog.fns.size hFns
    prog.main 0 mainOut hChkMain 0 hMainAt s [] [] rfl
  have hSEq : setStateStack s [] = s := by
    rw [← hEmpty, setStateStack_self]
  simp only [List.nil_append, List.length_nil, hSEq] at hSim
  unfold EvmProg.eval
  cases hEv : evalStmt prog.fns ctx prog.fns.size prog.main 0 s with
  | halt res =>
    rw [hEv] at hSim
    exact hSim
  | cont s' =>
    rw [hEv] at hSim
    rcases hSim with ⟨_, loc', base', _, _, hSpecEq, hRunEq⟩
    subst hSpecEq
    simp only [List.append_nil, Nat.zero_add] at hRunEq
    rw [RunPrefix.run_eq hRunEq]
    have hStopAt' : CodeAt ctx.code (stmtByteSize prog.main) (encodeHaltOp .stop ++ []) := hStopAt
    rw [jaune_run_at_haltOp hStopAt']
    exact ExitObsEq.refl _

/-- Running the compiled bytes from `pc = 0` and settling equals settling `prog.eval`. -/
theorem evmCompile_sound_jaune (prog : EvmProg) (code : ByteArray)
    (hComp : prog.compile = .ok code) (f : Jaune.Frame)
    (hCode : f.message.context.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    (Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) =
      (prog.eval f.message.context s >>= Jaune.settle f) :=
  (evmCompile_sound_jaune_exit prog code hComp f.message.context hCode s hEmpty).settle_eq f

/-- The same from a message call: `Jaune.enter` starts a frame at `pc = 0` with an empty stack, so no
hypothesis on either is left. -/
theorem evmCompile_sound_jaune_entered (prog : EvmProg) (code : ByteArray)
    (hComp : prog.compile = .ok code) (f : Jaune.Frame) (r : Jaune.Frame.Running)
    (hEnter : Jaune.enter f = .run r) (hCode : f.message.context.code = code) :
    (Jaune.Frame.run r >>= Jaune.settle f) = (prog.eval r.context r.state >>= Jaune.settle f) := by
  have hPcAndStk : r.pc = 0 ∧ r.context = f.message.context ∧ r.state.machine.stack = [] := by
    unfold Jaune.enter Jaune.enterWith at hEnter
    dsimp only at hEnter
    cases hw : f.message.transfer f.enteredWorld with
    | error _ => rw [hw] at hEnter; cases hEnter
    | ok world =>
      rw [hw] at hEnter; dsimp only at hEnter
      cases ha : f.message.codeAddress with
      | none => rw [ha] at hEnter; cases hEnter; exact ⟨rfl, rfl, rfl⟩
      | some addr =>
        rw [ha] at hEnter; dsimp only at hEnter
        split at hEnter
        · cases hEnter
        · cases hEnter; exact ⟨rfl, rfl, rfl⟩
  rcases hPcAndStk with ⟨hPc, hCtx, hStk⟩
  rcases r with ⟨pc, ctx, st⟩
  dsimp only at hPc hCtx hStk
  subst hPc; subst hCtx
  exact evmCompile_sound_jaune prog code hComp f hCode st hStk

/-! ## 4. One program run by the kernel -/

/-- Smoke-test program exercising `callFn`, `whileNz`, `ifNz`, EIP-1153 `TSTORE`/`TLOAD`,
    `MSTORE`, `KECCAK256`, and `RETURN` in one compiled bytecode artifact:
    sums `1 + 2 + 3 = 6` in transient slot `0x07` via a helper subroutine + loop, hashes the
    32-byte word `6` via `KECCAK256`, and returns the 32-byte digest. -/
private def smokeProg : EvmProg :=
  { fns := #[
      { name := "acc_tslot7"
        body := EvmDsl.tstore (EvmDsl.pushNat 7)
          (EvmDsl.eAdd (EvmDsl.eTload (EvmDsl.pushNat 7)) (EvmDsl.eMload (EvmDsl.pushNat 0x20))) }
    ]
    main := EvmDsl.seqList
      [ EvmDsl.mstore (EvmDsl.pushNat 0x20) (EvmDsl.pushNat 3)
      , EvmStmt.whileNz (EvmDsl.eMload (EvmDsl.pushNat 0x20))
          (EvmDsl.seqList
            [ EvmStmt.callFn 0
            , EvmDsl.mstore (EvmDsl.pushNat 0x20)
                (EvmDsl.eSub (EvmDsl.eMload (EvmDsl.pushNat 0x20)) (EvmDsl.pushNat 1)) ])
      , EvmStmt.seq (EvmDsl.eEq (EvmDsl.eTload (EvmDsl.pushNat 7)) (EvmDsl.pushNat 6))
          (EvmStmt.ifNz
            (EvmDsl.seqList
              [ EvmDsl.mstore (EvmDsl.pushNat 0x00) (EvmDsl.eTload (EvmDsl.pushNat 7))
              , EvmDsl.mstore (EvmDsl.pushNat 0x40) (EvmDsl.eKeccakMem (EvmDsl.pushNat 0x00) (EvmDsl.pushNat 32))
              , EvmDsl.seqList [EvmDsl.pushNat 32, EvmDsl.pushNat 0x40, .halt .returnOp] ])
            (EvmDsl.seqList [EvmDsl.pushNat 0, EvmDsl.pushNat 0, .halt .revertOp])) ] }

private def smokeTestContext (code : ByteArray) : Jaune.CallContext :=
  { (default : Jaune.CallContext) with
    caller := 0x1111111111111111111111111111111111111111
    recipient := 0x2222222222222222222222222222222222222222
    code := code
    block := { (default : Jaune.BlockContext) with fork := .osaka, number := 1, timestamp := 1700000000, gasLimit := 30000000, chainId := 1 } }

private def smokeInitState : Jaune.Frame.State :=
  { machine :=
      { stack := []
        memory := .empty
        gasLeft := 2000
        stateGas := { left := 0, baseline := 0, spilled := 0, committedSpill := 0 }
        returnData := [] }
    world := { state := .empty, transientStorage := .empty }
    substate := { logs := [], refund := 0, selfDestructs := .emptyWithCapacity,
                  accessedAddresses := .emptyWithCapacity, accessedStorageKeys := .emptyWithCapacity,
                  touchedAccounts := .emptyWithCapacity }
    trail := { createdAccounts := .emptyWithCapacity } }

private def smokeExpectedDigest : Jaune.Bytes :=
  (Jaune.Bytes.keccak (Jaune.U256.toBytes (Jaune.Nat.toU256 6))).toBytes

private def smokeAddr : Jaune.Address :=
  0x2222222222222222222222222222222222222222

private def smokeMkState (stk : List Jaune.U256) (mem : Jaune.Memory) (gas : Nat)
    (τ : Jaune.TransientStorage) : Jaune.Frame.State :=
  { smokeInitState with
    machine := { smokeInitState.machine with stack := stk, memory := mem, gasLeft := gas }
    world := { smokeInitState.world with transientStorage := τ } }

private theorem smoke_transient_get_set_self (τ : Jaune.TransientStorage) (a : Jaune.Address)
    (k v : Jaune.U256) :
    ((τ.setStorageValue a k v).getD a .empty).get k = v := by
  unfold Jaune.TransientStorage.setStorageValue
  let s : Std.TreeMap Jaune.U256 Jaune.U256 compare := τ.getD a .empty
  change ((τ.set a (Jaune.Storage.set s k v)).getD a .empty).get k = v
  rw [Std.TreeMap.getD_eq_getD_getElem?, Jaune.TransientStorage.getElem?_set]
  simp only [↓reduceIte]
  split
  · rename_i hEmpty
    have hEq : Jaune.Storage.set s k v = Std.TreeMap.empty :=
      Jaune.Std.TreeMap.eq_empty_of_isEmpty hEmpty
    by_cases hv : v = 0
    · subst hv; rfl
    · exfalso
      have hSet : Jaune.Storage.set s k v = s.insert k v := by
        simp only [Jaune.Storage.set, hv, ↓reduceIte]; rfl
      have hIns : (s.insert k v)[k]? = some v := by simp
      rw [← hSet, hEq] at hIns
      simp at hIns
  · simp only [Option.getD_some, Jaune.Storage.get, Jaune.Storage.set]
    by_cases hv : v = 0
    · subst hv
      simp [↓reduceIte, Std.TreeMap.getD_eq_getD_getElem?]
    · simp [hv, ↓reduceIte, Std.TreeMap.getD_eq_getD_getElem?]

private theorem smoke_getD_writeIfInBounds_lt {α : Type} (xs : Array α) (m : Nat) (zs : List α)
    (k : Nat) (d : α) (hk : k < m) :
    (Jaune.Array.writeIfInBounds xs m zs).getD k d = xs.getD k d := by
  induction zs generalizing xs m with
  | nil => rfl
  | cons z zs' ih =>
    simp only [Jaune.Array.writeIfInBounds]
    split
    · rename_i hLt
      rw [ih (xs.set m z hLt) (m + 1) (by omega)]
      simp only [Array.getD, Array.size_set]
      split
      · rename_i hkLt
        exact Array.getElem_set_ne hLt hkLt (Nat.ne_of_gt hk)
      · rfl
    · rfl

private theorem smoke_getD_writeIfInBounds {α : Type} (xs : Array α) (n : Nat) (bs : List α)
    (i : Nat) (d : α) (hFit : n + bs.length ≤ xs.size) (hi : i < bs.length) :
    (Jaune.Array.writeIfInBounds xs n bs).getD (n + i) d = bs[i] := by
  induction bs generalizing xs n i with
  | nil => cases hi
  | cons y ys ih =>
    simp only [Jaune.Array.writeIfInBounds]
    have hLt : n < xs.size := by simp at hFit; omega
    simp only [hLt, ↓reduceDIte]
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      rw [smoke_getD_writeIfInBounds_lt (xs.set n y hLt) (n + 1) ys n d (by omega)]
      simp [Array.getD, Array.size_set, hLt]
    | succ i' =>
      have hFit' : (n + 1) + ys.length ≤ (xs.set n y hLt).size := by
        simp only [Array.size_set]; simp at hFit; omega
      have hi' : i' < ys.length := by simp at hi; omega
      have hIdx : n + (i' + 1) = (n + 1) + i' := by omega
      rw [hIdx]
      exact ih (xs.set n y hLt) (n + 1) i' hFit' hi'

private theorem smoke_sliceD_go_eq {α : Type} (xs : Array α) (m : Nat) (bs : List α) (d : α)
    (hAt : ∀ i, (hi : i < bs.length) → xs.getD (m + i) d = bs[i])
    (k : Nat) (hk : k ≤ bs.length) (acc : List α) :
    Jaune.Array.sliceD.go xs acc m k d = bs.take k ++ acc := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    simp only [Jaune.Array.sliceD.go]
    rw [hAt k (by omega), ih (by omega) (bs[k] :: acc)]
    have hTk : bs.take (k + 1) = bs.take k ++ [bs[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hTk, List.append_assoc, List.singleton_append]

private theorem smoke_memory_read_write_32 (mem : Jaune.Memory) (off : Nat) (w : Jaune.U256) :
    ((mem.write off w.toBytes).read off 32).1 = w.toBytes := by
  have hLen : w.toBytes.length = 32 := Jaune.U256.length_toBytes w
  have hSlice : ∀ (arr : Array UInt8), off + w.toBytes.length ≤ arr.size →
      Jaune.Array.sliceD (Jaune.Array.writeIfInBounds arr off w.toBytes) off 32 0 = w.toBytes := by
    intro arr hFit
    have hEq : Jaune.Array.sliceD (Jaune.Array.writeIfInBounds arr off w.toBytes) off w.toBytes.length 0 =
        w.toBytes.take w.toBytes.length ++ [] :=
      smoke_sliceD_go_eq (Jaune.Array.writeIfInBounds arr off w.toBytes) off w.toBytes 0
        (fun i hi => smoke_getD_writeIfInBounds arr off w.toBytes i 0 hFit hi)
        w.toBytes.length (Nat.le_refl _) []
    rw [List.take_length, List.append_nil, hLen] at hEq
    exact hEq
  cases hBs : w.toBytes with
  | nil => rw [hBs] at hLen; cases hLen
  | cons b0 bs' =>
    simp only [Jaune.Memory.read, Jaune.Memory.write]
    split
    · split
      · rename_i hData
        simpa only [hBs] using hSlice mem.data (by rw [hBs]; exact hData)
      · have hSz : off + (b0 :: bs').length ≤
            (Jaune.Array.copyIfInBounds mem.data (Array.replicate (off + (b0 :: bs').length) 0)).size := by
          simp [Jaune.Array.size_copyIfInBounds]
        simpa only [hBs] using hSlice _ (by rw [hBs]; exact hSz)
    · have hCeil : off + (b0 :: bs').length ≤ Jaune.ceil32 (off + (b0 :: bs').length) := by
        unfold Jaune.ceil32; split <;> omega
      have hSz : off + (b0 :: bs').length ≤
          (Jaune.Array.copyIfInBounds mem.data
            (Array.replicate (Jaune.ceil32 (off + (b0 :: bs').length)) 0)).size := by
        simpa [Jaune.Array.size_copyIfInBounds] using hCeil
      simpa only [hBs] using hSlice _ (by rw [hBs]; exact hSz)

private theorem smoke_memory_write_32_size (mem : Jaune.Memory) (off : Nat) (w : Jaune.U256)
    (h32 : 32 ∣ mem.size) :
    (mem.write off w.toBytes).size = Jaune.memorySizeAfterAccess mem.size off 32 := by
  simpa only [Jaune.U256.length_toBytes] using Jaune.MemoryEffect.write_size h32 off w.toBytes

private theorem smoke_memory_extend_eq (mem : Jaune.Memory) (off : Nat)
    (h32 : 32 ∣ mem.size) (hLe : off + 32 ≤ mem.size) :
    mem.extend off 32 = mem := by
  rcases mem with ⟨data, sz, wf⟩
  obtain ⟨k, rfl⟩ := h32
  dsimp only at hLe
  have hSz : Jaune.memorySizeAfterAccess (32 * k) off 32 = 32 * k := by
    have hNe : (32 : Nat) ≠ 0 := by decide
    have h1 : 32 * k / 32 = k := by omega
    have h2 : 32 * k % 32 = 0 := by omega
    have h3 : (off + 32) / 32 + (if (off + 32) % 32 = 0 then 0 else 1) ≤ k := by
      split <;> omega
    simp only [Jaune.memorySizeAfterAccess, hNe, ↓reduceIte, Jaune.ceilDiv, h1, h2, Nat.add_zero]
    omega
  simp only [Jaune.Memory.extend, hSz]

private theorem smoke_padHidden (hidden : Nat) (stk : List Jaune.U256) (mem : Jaune.Memory)
    (gas : Nat) (τ : Jaune.TransientStorage) :
    padHiddenStack hidden (smokeMkState stk mem gas τ) =
      smokeMkState (stk ++ List.replicate hidden 0) mem gas τ := rfl

private theorem smoke_stripHidden (hidden : Nat) (stk : List Jaune.U256) (mem : Jaune.Memory)
    (gas : Nat) (τ : Jaune.TransientStorage) :
    stripHiddenStack hidden (smokeMkState (stk ++ List.replicate hidden 0) mem gas τ) =
      smokeMkState stk mem gas τ := by
  unfold stripHiddenStack setStateStack smokeMkState
  simp [Jaune.Frame.State.withMachine, List.length_append, List.length_replicate, List.take_left']

private theorem smoke_osaka_push0 (code : ByteArray) :
    (smokeTestContext code).block.rules.opcodes.push0 = true := rfl

private theorem smoke_osaka_transient (code : ByteArray) :
    (smokeTestContext code).block.rules.opcodes.transient = true := rfl

private theorem smoke_osaka_stateGas (code : ByteArray) :
    (smokeTestContext code).block.rules.stateGas.isSome = false := rfl

private theorem smoke_step_push0 (code : ByteArray) (hidden : Nat) (stk : List Jaune.U256)
    (mem : Jaune.Memory) (gas : Nat) (τ : Jaune.TransientStorage)
    (hGas : 2 ≤ gas) (hRoom : stk.length + hidden < 1024) :
    evalPrimOp hidden (.coreOp 0x5f) (smokeTestContext code) (smokeMkState stk mem gas τ) =
      .cont (smokeMkState (0 :: stk) mem (gas - 2) τ) := by
  have hPrim : primOpToNextOp (.coreOp 0x5f) = some (.push [] (by decide)) := rfl
  unfold evalPrimOp runNextOpJaune
  rw [hPrim]
  dsimp only
  have hStep := Jaune.SymbolicPush.step_success
    ⟨0, smokeTestContext code, padHiddenStack hidden (smokeMkState stk mem gas τ)⟩ [] (by decide)
    (by simp [Jaune.SymbolicPush.cost, padHiddenStack, setStateStack, smokeMkState, Jaune.Gas.base]; exact hGas)
    (by simp [padHiddenStack, setStateStack, smokeMkState]; exact hRoom)
    (Or.inr (smoke_osaka_push0 code))
  rw [hStep]
  dsimp only [Jaune.SymbolicPush.post, Jaune.SymbolicPush.cost, Jaune.Gas.base,
    padHiddenStack, setStateStack, smokeMkState, Jaune.Frame.State.withMachine]
  change StmtResult.cont (stripHiddenStack hidden
    (smokeMkState ((0 :: stk) ++ List.replicate hidden 0) mem (gas - 2) τ)) = _
  rw [smoke_stripHidden]; rfl

private theorem smoke_step_push1 (code : ByteArray) (hidden : Nat) (b : UInt8)
    (stk : List Jaune.U256) (mem : Jaune.Memory) (gas : Nat) (τ : Jaune.TransientStorage)
    (hGas : 3 ≤ gas) (hRoom : stk.length + hidden < 1024) :
    evalPrimOp hidden (.pushBytes [b]) (smokeTestContext code) (smokeMkState stk mem gas τ) =
      .cont (smokeMkState (Jaune.Bytes.toU256 [b] :: stk) mem (gas - 3) τ) := by
  have hLen : (1 : Nat) ≤ ([b] : List UInt8).length ∧ ([b] : List UInt8).length ≤ 32 := by simp
  have hPrim : primOpToNextOp (.pushBytes [b]) = some (.push [b] hLen.2) := by
    simp [primOpToNextOp]
  unfold evalPrimOp runNextOpJaune
  rw [hPrim]
  dsimp only
  have hStep := Jaune.SymbolicPush.step_success
    ⟨0, smokeTestContext code, padHiddenStack hidden (smokeMkState stk mem gas τ)⟩ [b] hLen.2
    (by simp [Jaune.SymbolicPush.cost, padHiddenStack, setStateStack, smokeMkState, Jaune.Gas.veryLow]; exact hGas)
    (by simp [padHiddenStack, setStateStack, smokeMkState]; exact hRoom)
    (Or.inl (by simp))
  rw [hStep]
  dsimp only [Jaune.SymbolicPush.post, Jaune.SymbolicPush.cost, Jaune.Gas.veryLow,
    padHiddenStack, setStateStack, smokeMkState, Jaune.Frame.State.withMachine]
  change StmtResult.cont (stripHiddenStack hidden
    (smokeMkState ((Jaune.Bytes.toU256 [b] :: stk) ++ List.replicate hidden 0) mem (gas - 3) τ)) = _
  rw [smoke_stripHidden]; rfl

private theorem smoke_step_word2 (code : ByteArray) (hidden : Nat) (op : UInt8)
    (pOp : Jaune.PlainOp) (f : Jaune.U256 → Jaune.U256 → Jaune.U256)
    (hPrim : primOpToNextOp (.coreOp op) = some (.plain pOp))
    (hFam : Jaune.PlainOp.family pOp = .word (.binary f Jaune.Gas.veryLow))
    (a b : Jaune.U256) (stk : List Jaune.U256) (mem : Jaune.Memory) (gas : Nat)
    (τ : Jaune.TransientStorage) (hGas : 3 ≤ gas) (hRoom : stk.length + hidden < 1024) :
    evalPrimOp hidden (.coreOp op) (smokeTestContext code) (smokeMkState (a :: b :: stk) mem gas τ) =
      .cont (smokeMkState (f a b :: stk) mem (gas - 3) τ) := by
  unfold evalPrimOp runNextOpJaune
  rw [hPrim]
  dsimp only
  simp only [Jaune.NextOp.step, Jaune.PlainOp.step, Jaune.PlainOp.stepCore, Jaune.Family.step, hFam,
    Jaune.Frame.State.liftMachine, Jaune.WordRow.step, Jaune.WordRow.binary,
    Jaune.Machine.popWords, Jaune.Machine.pop, Jaune.Machine.chargeGas, Jaune.safeSub,
    Jaune.Machine.push, Jaune.Gas.veryLow, padHiddenStack, setStateStack, smokeMkState,
    Jaune.Frame.State.withMachine, List.cons_append, bind, Except.bind, pure, Except.pure,
    ↓reduceIte]
  have hRoom' : (stk ++ List.replicate hidden 0).length < 1024 := by
    simp [List.length_append, List.length_replicate]; exact hRoom
  simp only [hGas, hRoom', ↓reduceIte, Jaune.Step.ofHalt]
  change StmtResult.cont (stripHiddenStack hidden
    (smokeMkState ((f a b :: stk) ++ List.replicate hidden 0) mem (gas - 3) τ)) = _
  rw [smoke_stripHidden]; rfl

private theorem smoke_step_mstore (code : ByteArray) (hidden : Nat) (off val : Jaune.U256)
    (stk : List Jaune.U256) (mem : Jaune.Memory) (gas cost : Nat) (τ : Jaune.TransientStorage)
    (hCost : cost = 3 + (Jaune.calculateMemoryGasCost (Jaune.memorySizeAfterAccesses mem.size [(off.toNat, 32)]) -
        Jaune.calculateMemoryGasCost mem.size))
    (hGas : cost ≤ gas) :
    evalPrimOp hidden (.coreOp 0x52) (smokeTestContext code) (smokeMkState (off :: val :: stk) mem gas τ) =
      .cont (smokeMkState stk (mem.write off.toNat val.toBytes) (gas - cost) τ) := by
  have hPrim : primOpToNextOp (.coreOp 0x52) = some (.plain .mstore) := by decide
  have hGas' : 3 + (Jaune.calculateMemoryGasCost (Jaune.memorySizeAfterAccesses mem.size [(off.toNat, 32)]) -
      Jaune.calculateMemoryGasCost mem.size) ≤ gas := by rw [← hCost]; exact hGas
  unfold evalPrimOp runNextOpJaune
  rw [hPrim]
  dsimp only
  simp only [Jaune.NextOp.step, Jaune.PlainOp.step, Jaune.PlainOp.stepCore, Jaune.Family.step,
    Jaune.PlainOp.family, Jaune.Frame.State.liftMachine, Jaune.MemoryRow.step,
    Jaune.MemoryEffect.ranges, Jaune.MemoryEffect.apply, Jaune.Machine.popWords, Jaune.Machine.pop,
    Jaune.Machine.chargeGas, Jaune.safeSub, Jaune.Machine.memoryExpansionCost, Jaune.Gas.veryLow,
    padHiddenStack, setStateStack, smokeMkState, Jaune.Frame.State.withMachine,
    List.cons_append, bind, Except.bind, pure, Except.pure, ↓reduceIte, hGas', Jaune.Step.ofHalt]
  rw [← hCost]
  change StmtResult.cont (stripHiddenStack hidden
    (smokeMkState (stk ++ List.replicate hidden 0) (mem.write off.toNat val.toBytes) (gas - cost) τ)) = _
  rw [smoke_stripHidden]; rfl

private theorem smoke_step_mload (code : ByteArray) (hidden : Nat) (off : Jaune.U256)
    (stk : List Jaune.U256) (mem : Jaune.Memory) (gas cost : Nat) (τ : Jaune.TransientStorage)
    (hCost : cost = 3 + (Jaune.calculateMemoryGasCost (Jaune.memorySizeAfterAccesses mem.size [(off.toNat, 32)]) -
        Jaune.calculateMemoryGasCost mem.size))
    (hGas : cost ≤ gas) (hRoom : stk.length + hidden < 1024) :
    evalPrimOp hidden (.coreOp 0x51) (smokeTestContext code) (smokeMkState (off :: stk) mem gas τ) =
      .cont (smokeMkState (Jaune.Bytes.toU256 (mem.read off.toNat 32).1 :: stk)
        (mem.read off.toNat 32).2 (gas - cost) τ) := by
  have hPrim : primOpToNextOp (.coreOp 0x51) = some (.plain .mload) := by decide
  have hGas' : 3 + (Jaune.calculateMemoryGasCost (Jaune.memorySizeAfterAccesses mem.size [(off.toNat, 32)]) -
      Jaune.calculateMemoryGasCost mem.size) ≤ gas := by rw [← hCost]; exact hGas
  have hRoom' : (stk ++ List.replicate hidden 0).length < 1024 := by
    simp [List.length_append, List.length_replicate]; exact hRoom
  unfold evalPrimOp runNextOpJaune
  rw [hPrim]
  dsimp only
  simp only [Jaune.NextOp.step, Jaune.PlainOp.step, Jaune.PlainOp.stepCore, Jaune.Family.step,
    Jaune.PlainOp.family, Jaune.Frame.State.liftMachine, Jaune.MemoryRow.step,
    Jaune.MemoryEffect.ranges, Jaune.MemoryEffect.apply, Jaune.Machine.popWords, Jaune.Machine.pop,
    Jaune.Machine.chargeGas, Jaune.safeSub, Jaune.Machine.push, Jaune.Machine.memoryExpansionCost,
    Jaune.Gas.veryLow, padHiddenStack, setStateStack, smokeMkState, Jaune.Frame.State.withMachine,
    List.cons_append, bind, Except.bind, ↓reduceIte, hGas', hRoom',
    Jaune.Step.ofHalt]
  rw [← hCost]
  change StmtResult.cont (stripHiddenStack hidden
    (smokeMkState ((Jaune.Bytes.toU256 (mem.read off.toNat 32).1 :: stk) ++ List.replicate hidden 0)
      (mem.read off.toNat 32).2 (gas - cost) τ)) = _
  rw [smoke_stripHidden]; rfl

private theorem smoke_step_tload (code : ByteArray) (hidden : Nat) (k : Jaune.U256)
    (stk : List Jaune.U256) (mem : Jaune.Memory) (gas : Nat) (τ : Jaune.TransientStorage)
    (hGas : 100 ≤ gas) (hRoom : stk.length + hidden < 1024) :
    evalPrimOp hidden (.coreOp 0x5c) (smokeTestContext code) (smokeMkState (k :: stk) mem gas τ) =
      .cont (smokeMkState ((τ.getD smokeAddr .empty).get k :: stk) mem (gas - 100) τ) := by
  have hPrim : primOpToNextOp (.coreOp 0x5c) = some (.plain .tload) := by decide
  have hAvail : (smokeTestContext code).block.rules.opcodes.transient = true := smoke_osaka_transient code
  have hRecip : (smokeTestContext code).recipient = smokeAddr := rfl
  have hRoom' : (stk ++ List.replicate hidden 0).length < 1024 := by
    simp [List.length_append, List.length_replicate]; exact hRoom
  unfold evalPrimOp runNextOpJaune
  rw [hPrim]
  dsimp only
  simp only [Jaune.NextOp.step, Jaune.PlainOp.step, Jaune.PlainOp.stepCore, Jaune.Family.step,
    Jaune.PlainOp.family, Jaune.Frame.State.liftRead, Jaune.Frame.State.applyReadTouch,
    Jaune.Frame.State.readView, Jaune.Frame.State.withMachine, Jaune.ReadRow.step,
    Jaune.ReadTarget.pop, Jaune.ReadTarget.readKey, Jaune.ReadPrice.quote,
    Jaune.ReadResult.finish, Jaune.Machine.pop, Jaune.Machine.chargeGas, Jaune.safeSub,
    Jaune.Machine.push, Jaune.Gas.warmStorageReadCost, hAvail, hRecip, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, padHiddenStack, setStateStack, smokeMkState,
    List.cons_append, hGas, hRoom', Jaune.Step.ofHalt]
  change StmtResult.cont (stripHiddenStack hidden
    (smokeMkState (((τ.getD smokeAddr .empty).get k :: stk) ++ List.replicate hidden 0) mem (gas - 100) τ)) = _
  rw [smoke_stripHidden]; rfl

private theorem smoke_step_tstore (code : ByteArray) (hidden : Nat) (k v : Jaune.U256)
    (stk : List Jaune.U256) (mem : Jaune.Memory) (gas : Nat) (τ : Jaune.TransientStorage)
    (hGas : 100 ≤ gas) :
    evalPrimOp hidden (.coreOp 0x5d) (smokeTestContext code) (smokeMkState (k :: v :: stk) mem gas τ) =
      .cont (smokeMkState stk mem (gas - 100) (τ.setStorageValue smokeAddr k v)) := by
  have hPrim : primOpToNextOp (.coreOp 0x5d) = some (.plain .tstore) := by decide
  have hAvail : (smokeTestContext code).block.rules.opcodes.transient = true := smoke_osaka_transient code
  have hSg : (smokeTestContext code).block.rules.stateGas.isSome = false := smoke_osaka_stateGas code
  have hRecip : (smokeTestContext code).recipient = smokeAddr := rfl
  have hStatic : (smokeTestContext code).isStatic = false := rfl
  unfold evalPrimOp runNextOpJaune
  rw [hPrim]
  dsimp only
  simp only [Jaune.NextOp.step, Jaune.PlainOp.step, Jaune.PlainOp.stepCore, Jaune.Family.step,
    Jaune.PlainOp.family, Jaune.Frame.State.liftStore, Jaune.Frame.State.applyStoreTouch,
    Jaune.Frame.State.setTransientValue, Jaune.Frame.State.withTransientStorage,
    Jaune.Frame.State.withWorld, Jaune.Frame.State.withMachine, Jaune.TstoreRow.ofRules,
    Jaune.TstoreRow.step, Jaune.Machine.pop, Jaune.Machine.chargeGas, Jaune.safeSub,
    Jaune.Gas.warmStorageReadCost, hAvail, hSg, hRecip, hStatic, Bool.not_true, Bool.false_eq_true,
    Bool.and_false, ↓reduceIte, padHiddenStack, setStateStack, smokeMkState,
    List.cons_append, hGas, Jaune.Step.ofHalt]
  change StmtResult.cont (stripHiddenStack hidden
    (smokeMkState (stk ++ List.replicate hidden 0) mem (gas - 100) (τ.setStorageValue smokeAddr k v))) = _
  rw [smoke_stripHidden]; rfl

private theorem smoke_step_keccak (code : ByteArray) (hidden : Nat) (off len : Jaune.U256)
    (stk : List Jaune.U256) (mem : Jaune.Memory) (gas cost : Nat) (τ : Jaune.TransientStorage)
    (hCost : cost = 30 + 6 * Jaune.ceilDiv len.toNat 32 +
        (Jaune.calculateMemoryGasCost (Jaune.memorySizeAfterAccesses mem.size [(off.toNat, len.toNat)]) -
         Jaune.calculateMemoryGasCost mem.size))
    (hGas : cost ≤ gas) (hRoom : stk.length + hidden < 1024) :
    evalPrimOp hidden (.coreOp 0x20) (smokeTestContext code) (smokeMkState (off :: len :: stk) mem gas τ) =
      .cont (smokeMkState ((mem.read off.toNat len.toNat).1.keccak :: stk)
        (mem.read off.toNat len.toNat).2 (gas - cost) τ) := by
  have hPrim : primOpToNextOp (.coreOp 0x20) = some (.plain .keccak256) := by decide
  have hGas' : 30 + 6 * Jaune.ceilDiv len.toNat 32 +
      (Jaune.calculateMemoryGasCost (Jaune.memorySizeAfterAccesses mem.size [(off.toNat, len.toNat)]) -
       Jaune.calculateMemoryGasCost mem.size) ≤ gas := by rw [← hCost]; exact hGas
  have hRoom' : (stk ++ List.replicate hidden 0).length < 1024 := by
    simp [List.length_append, List.length_replicate]; exact hRoom
  unfold evalPrimOp runNextOpJaune
  rw [hPrim]
  dsimp only
  simp only [Jaune.NextOp.step, Jaune.PlainOp.step]
  rw [Jaune.PlainOp.stepCore_keccak256_eq_reference]
  simp only [Jaune.Frame.State.liftMachine, Jaune.Frame.State.withMachine, Jaune.Machine.popToNat,
    Jaune.Machine.pop, Jaune.Machine.chargeGas, Jaune.safeSub, Jaune.Machine.readMemory,
    Jaune.Machine.push, Jaune.Machine.memoryExpansionCost, Jaune.Gas.keccak256,
    Jaune.Gas.keccak256Word, padHiddenStack, setStateStack, smokeMkState, List.cons_append,
    bind, Except.bind, hGas', hRoom', ↓reduceIte, Jaune.Step.ofHalt]
  rw [← hCost]
  change StmtResult.cont (stripHiddenStack hidden
    (smokeMkState (((mem.read off.toNat len.toNat).1.keccak :: stk) ++ List.replicate hidden 0)
      (mem.read off.toNat len.toNat).2 (gas - cost) τ)) = _
  rw [smoke_stripHidden]; rfl

private theorem smoke_step_return (code : ByteArray) (off len : Jaune.U256)
    (mem : Jaune.Memory) (gas cost : Nat) (τ : Jaune.TransientStorage)
    (hCost : cost = Jaune.calculateMemoryGasCost (Jaune.memorySizeAfterAccesses mem.size [(off.toNat, len.toNat)]) -
        Jaune.calculateMemoryGasCost mem.size)
    (hGas : cost ≤ gas) :
    evalHaltOp 0 .returnOp (smokeTestContext code) (smokeMkState [off, len] mem gas τ) =
      .ok (.finished (mem.read off.toNat len.toNat).1
        (smokeMkState [] (mem.read off.toNat len.toNat).2 (gas - cost) τ)) := by
  have hGas' : Jaune.calculateMemoryGasCost (Jaune.memorySizeAfterAccesses mem.size [(off.toNat, len.toNat)]) -
      Jaune.calculateMemoryGasCost mem.size ≤ gas := by rw [← hCost]; exact hGas
  unfold evalHaltOp Jaune.HaltOp.step Jaune.Frame.Exit.catchHalt
  simp only [padHiddenStack, setStateStack, List.replicate_zero, List.append_nil, smokeMkState,
    Jaune.Frame.State.withMachine, Jaune.Frame.State.popToNat, Jaune.Frame.State.liftMachineValue,
    Jaune.Frame.State.liftMachine, Jaune.Frame.State.chargeGas,
    Jaune.Frame.State.memoryExpansionCost,
    Jaune.Machine.popToNat, Jaune.Machine.pop, Jaune.Machine.chargeGas, Jaune.safeSub,
    Jaune.Machine.memoryExpansionCost, Jaune.Machine.readMemory, bind, Except.bind, pure,
    Except.pure, hGas', ↓reduceIte]
  rw [← hCost]

private theorem smoke_glue_jumpdest (stk : List Jaune.U256) (mem : Jaune.Memory) (gas : Nat)
    (τ : Jaune.TransientStorage) (hGas : 1 ≤ gas) :
    stepGlueJumpdest (smokeMkState stk mem gas τ) = .ok (smokeMkState stk mem (gas - 1) τ) := by
  unfold stepGlueJumpdest
  simp [Jaune.Frame.State.chargeGas, Jaune.Frame.State.liftMachine, Jaune.Frame.State.withMachine,
    Jaune.Machine.chargeGas, Jaune.safeSub, Jaune.Gas.jumpdest, smokeMkState, hGas]

private theorem smoke_glue_push2 (stk : List Jaune.U256) (mem : Jaune.Memory) (gas : Nat)
    (τ : Jaune.TransientStorage) (w : Jaune.U256) (hGas : 3 ≤ gas) (hRoom : stk.length < 1024) :
    stepGluePush2 (smokeMkState stk mem gas τ) w = .ok (smokeMkState (w :: stk) mem (gas - 3) τ) := by
  unfold stepGluePush2
  simp [Jaune.Frame.State.chargeGas, Jaune.Frame.State.push, Jaune.Frame.State.liftMachine,
    Jaune.Frame.State.withMachine, Jaune.Machine.chargeGas, Jaune.Machine.push, Jaune.safeSub,
    Jaune.Gas.veryLow, smokeMkState, hGas, hRoom]

private theorem smoke_glue_jump (t : Jaune.U256) (stk : List Jaune.U256) (mem : Jaune.Memory)
    (gas : Nat) (τ : Jaune.TransientStorage) (hGas : 8 ≤ gas) :
    stepGlueJump (smokeMkState (t :: stk) mem gas τ) = .ok (smokeMkState stk mem (gas - 8) τ) := by
  unfold stepGlueJump
  simp [Jaune.Frame.State.pop, Jaune.Frame.State.liftMachineValue, Jaune.Frame.State.chargeGas,
    Jaune.Frame.State.liftMachine, Jaune.Frame.State.withMachine, Jaune.Machine.pop,
    Jaune.Machine.chargeGas, Jaune.safeSub, Jaune.Gas.mid, smokeMkState, hGas]

private theorem smoke_glue_jumpi (t cond : Jaune.U256) (stk : List Jaune.U256) (mem : Jaune.Memory)
    (gas : Nat) (τ : Jaune.TransientStorage) (hGas : 10 ≤ gas) :
    stepGlueJumpi (smokeMkState (t :: cond :: stk) mem gas τ) =
      .ok (cond, smokeMkState stk mem (gas - 10) τ) := by
  unfold stepGlueJumpi
  simp [Jaune.Frame.State.pop, Jaune.Frame.State.liftMachineValue, Jaune.Frame.State.chargeGas,
    Jaune.Frame.State.liftMachine, Jaune.Frame.State.withMachine, Jaune.Machine.pop,
    Jaune.Machine.chargeGas, Jaune.safeSub, Jaune.Gas.high, smokeMkState, hGas]

private theorem smoke_glue_iszero (code : ByteArray) (x : Jaune.U256) (stk : List Jaune.U256)
    (mem : Jaune.Memory) (gas : Nat) (τ : Jaune.TransientStorage)
    (hGas : 3 ≤ gas) (hRoom : stk.length < 1024) :
    stepGlueIszero (smokeTestContext code) (smokeMkState (x :: stk) mem gas τ) =
      .ok (smokeMkState (Jaune.U256.eqCheck x 0 :: stk) mem (gas - 3) τ) := by
  unfold stepGlueIszero
  simp only [Jaune.PlainOp.stepCore, Jaune.Family.step, Jaune.PlainOp.family,
    Jaune.Frame.State.liftMachine, Jaune.Frame.State.withMachine, Jaune.WordRow.step,
    Jaune.WordRow.unary, Jaune.Machine.popWords, Jaune.Machine.pop, Jaune.Machine.chargeGas,
    Jaune.safeSub, Jaune.Machine.push, Jaune.Gas.veryLow, smokeMkState, bind, Except.bind,
    ↓reduceIte, hGas, hRoom]

private theorem smoke_push0_def : EvmDsl.pushNat 0 = .prim (.coreOp 0x5f) := rfl
private theorem smoke_push1_def : EvmDsl.pushNat 1 = .prim (.pushBytes [1]) := rfl
private theorem smoke_push3_def : EvmDsl.pushNat 3 = .prim (.pushBytes [3]) := rfl
private theorem smoke_push6_def : EvmDsl.pushNat 6 = .prim (.pushBytes [6]) := rfl
private theorem smoke_push7_def : EvmDsl.pushNat 7 = .prim (.pushBytes [7]) := rfl
private theorem smoke_push32_def : EvmDsl.pushNat 32 = .prim (.pushBytes [32]) := rfl
private theorem smoke_push64_def : EvmDsl.pushNat 64 = .prim (.pushBytes [64]) := rfl

private theorem smoke_eval_loop_iter (code : ByteArray) (mem : Jaune.Memory)
    (n acc : Jaune.U256) (gas : Nat) (τ : Jaune.TransientStorage)
    (hMemSz : mem.size = 64)
    (hMemRead : (mem.read 32 32).1 = n.toBytes)
    (hT7 : (τ.getD smokeAddr .empty).get (Jaune.Nat.toU256 7) = acc)
    (hNz : Jaune.U256.eqCheck n 0 = 0)
    (hGas : 291 ≤ gas) :
    let condS := EvmDsl.eMload (EvmDsl.pushNat 0x20)
    let bodyS := EvmDsl.seqList
      [ EvmStmt.callFn 0
      , EvmDsl.mstore (EvmDsl.pushNat 0x20)
          (EvmDsl.eSub (EvmDsl.eMload (EvmDsl.pushNat 0x20)) (EvmDsl.pushNat 1)) ]
    ∀ fuel,
      evalWhileLoop (smokeTestContext code)
        (evalStmt smokeProg.fns (smokeTestContext code) 1 condS 0)
        (evalStmt smokeProg.fns (smokeTestContext code) 1 bodyS 0)
        0 (fuel + 1) (smokeMkState [] mem gas τ) =
      evalWhileLoop (smokeTestContext code)
        (evalStmt smokeProg.fns (smokeTestContext code) 1 condS 0)
        (evalStmt smokeProg.fns (smokeTestContext code) 1 bodyS 0)
        0 fuel (smokeMkState [] (mem.write 32 (n - 1).toBytes) (gas - 291)
          (τ.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (acc + n))) := by
  intro condS bodyS fuel
  have hExt : (mem.read 32 32).2 = mem :=
    smoke_memory_extend_eq mem 32 (by rw [hMemSz]; decide) (by omega)
  have hReadVal : Jaune.Bytes.toU256 (mem.read 32 32).1 = n := by
    rw [hMemRead]; exact Jaune.U256.toU256_toBytes n
  have hMemCost0 :
      3 + (Jaune.calculateMemoryGasCost (Jaune.memorySizeAfterAccesses mem.size [(32, 32)]) -
           Jaune.calculateMemoryGasCost mem.size) = 3 := by
    rw [hMemSz]; decide
  have hAddPrim : primOpToNextOp (.coreOp 0x01) = some (.plain .add) := by decide
  have hSubPrim : primOpToNextOp (.coreOp 0x03) = some (.plain .sub) := by decide
  have hAddFam : Jaune.PlainOp.family .add = .word (.binary (· + ·) Jaune.Gas.veryLow) := rfl
  have hSubFam : Jaune.PlainOp.family .sub = .word (.binary (· - ·) Jaune.Gas.veryLow) := rfl
  have hCond :
      evalStmt smokeProg.fns (smokeTestContext code) 1 condS 0 (smokeMkState [] mem (gas - 1) τ) =
        .cont (smokeMkState [n] mem (gas - 7) τ) := by
    simp only [condS, EvmDsl.eMload, EvmDsl.unOp, smoke_push32_def, evalStmt]
    rw [smoke_step_push1 code 0 0x20 [] mem (gas - 1) τ (by omega) (by decide)]
    dsimp only
    rw [smoke_step_mload code 0 (Jaune.Bytes.toU256 [0x20]) [] mem (gas - 1 - 3) 3 τ
      hMemCost0.symm (by omega) (by decide)]
    have hEqG : gas - 1 - 3 - 3 = gas - 7 := by omega
    change StmtResult.cont (smokeMkState [Jaune.Bytes.toU256 (mem.read 32 32).1] (mem.read 32 32).2 _ τ) = _
    rw [hReadVal, hExt, hEqG]
  have hCall :
      evalStmt smokeProg.fns (smokeTestContext code) 1 (.callFn 0) 0 (smokeMkState [] mem (gas - 23) τ) =
        .cont (smokeMkState [] mem (gas - 262) (τ.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (acc + n))) := by
    have hFn0 : smokeProg.fns[0]? = some
        { name := "acc_tslot7"
          body := EvmDsl.tstore (EvmDsl.pushNat 7)
            (EvmDsl.eAdd (EvmDsl.eTload (EvmDsl.pushNat 7)) (EvmDsl.eMload (EvmDsl.pushNat 0x20))) } := rfl
    unfold evalStmt
    simp only [Nat.lt_succ_self, ↓reduceIte, hFn0, smoke_padHidden, List.replicate_zero,
      List.append_nil]
    rw [smoke_glue_push2 [] mem (gas - 23) τ 0 (by omega) (by decide)]
    dsimp only
    rw [smoke_glue_push2 [0] mem (gas - 23 - 3) τ 0 (by omega) (by decide)]
    dsimp only
    rw [smoke_glue_jump 0 [0] mem (gas - 23 - 3 - 3) τ (by omega)]
    dsimp only
    rw [smoke_glue_jumpdest [0] mem (gas - 23 - 3 - 3 - 8) τ (by omega)]
    dsimp only
    have hBody :
        evalStmt smokeProg.fns (smokeTestContext code) 0
          (EvmDsl.tstore (EvmDsl.pushNat 7)
            (EvmDsl.eAdd (EvmDsl.eTload (EvmDsl.pushNat 7)) (EvmDsl.eMload (EvmDsl.pushNat 0x20))))
          1 (smokeMkState [] mem (gas - 38) τ) =
        .cont (smokeMkState [] mem (gas - 253) (τ.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (acc + n))) := by
      simp only [EvmDsl.tstore, EvmDsl.eAdd, EvmDsl.eTload, EvmDsl.eMload, EvmDsl.binOp, EvmDsl.unOp,
        EvmDsl.seqList, smoke_push7_def, smoke_push32_def, evalStmt]
      rw [smoke_step_push1 code 1 0x20 [] mem (gas - 38) τ (by omega) (by decide)]
      dsimp only
      rw [smoke_step_mload code 1 (Jaune.Bytes.toU256 [0x20]) [] mem (gas - 38 - 3) 3 τ
        hMemCost0.symm (by omega) (by decide)]
      dsimp only
      have h32Nat : (Jaune.Bytes.toU256 [0x20]).toNat = 32 := rfl
      rw [h32Nat, hReadVal, hExt]
      rw [smoke_step_push1 code 1 7 [n] mem (gas - 38 - 3 - 3) τ (by omega) (by simp)]
      dsimp only
      rw [smoke_step_tload code 1 (Jaune.Bytes.toU256 [7]) [n] mem (gas - 38 - 3 - 3 - 3) τ (by omega) (by simp)]
      have h7 : Jaune.Bytes.toU256 [7] = Jaune.Nat.toU256 7 := rfl
      rw [h7, hT7]
      dsimp only
      rw [smoke_step_word2 code 1 0x01 .add (· + ·) hAddPrim hAddFam acc n [] mem
        (gas - 38 - 3 - 3 - 3 - 100) τ (by omega) (by decide)]
      dsimp only
      rw [smoke_step_push1 code 1 7 [acc + n] mem (gas - 38 - 3 - 3 - 3 - 100 - 3) τ (by omega) (by simp)]
      dsimp only
      rw [smoke_step_tstore code 1 (Jaune.Bytes.toU256 [7]) (acc + n) [] mem
        (gas - 38 - 3 - 3 - 3 - 100 - 3 - 3) τ (by omega)]
      have hEqG : gas - 38 - 3 - 3 - 3 - 100 - 3 - 3 - 100 = gas - 253 := by omega
      rw [h7, hEqG]
    have hEq38 : gas - 23 - 3 - 3 - 8 - 1 = gas - 38 := by omega
    change (match evalStmt smokeProg.fns (smokeTestContext code) 0 _ 1
      (smokeMkState [] mem (gas - 23 - 3 - 3 - 8 - 1) τ) with | StmtResult.halt r => StmtResult.halt r | StmtResult.cont s => _) = _
    rw [hEq38, hBody]
    dsimp only
    have hStkLen0 : (smokeMkState [] mem (gas - 23) τ).machine.stack = [] := rfl
    simp only [smoke_padHidden, hStkLen0, List.length_nil, Nat.add_zero, List.nil_append, List.replicate_one]
    rw [smoke_glue_jump 0 [] mem (gas - 253) _ (by omega)]
    dsimp only
    rw [smoke_glue_jumpdest [] mem (gas - 253 - 8) _ (by omega)]
    dsimp only
    have hEq262 : gas - 253 - 8 - 1 = gas - 262 := by omega
    rw [hEq262]; rfl
  have hDec :
      evalStmt smokeProg.fns (smokeTestContext code) 1
        (EvmDsl.mstore (EvmDsl.pushNat 0x20)
          (EvmDsl.eSub (EvmDsl.eMload (EvmDsl.pushNat 0x20)) (EvmDsl.pushNat 1)))
        0 (smokeMkState [] mem (gas - 262) (τ.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (acc + n))) =
      .cont (smokeMkState [] (mem.write 32 (n - 1).toBytes) (gas - 280)
        (τ.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (acc + n))) := by
    simp only [EvmDsl.mstore, EvmDsl.eSub, EvmDsl.eMload, EvmDsl.binOp, EvmDsl.unOp,
      EvmDsl.seqList, smoke_push1_def, smoke_push32_def, evalStmt]
    rw [smoke_step_push1 code 0 1 [] mem (gas - 262) _ (by omega) (by decide)]
    dsimp only
    rw [smoke_step_push1 code 0 0x20 [Jaune.Bytes.toU256 [1]] mem (gas - 262 - 3) _ (by omega) (by decide)]
    dsimp only
    rw [smoke_step_mload code 0 (Jaune.Bytes.toU256 [0x20]) [Jaune.Bytes.toU256 [1]] mem
      (gas - 262 - 3 - 3) 3 _ hMemCost0.symm (by omega) (by decide)]
    dsimp only
    have h32Nat : (Jaune.Bytes.toU256 [0x20]).toNat = 32 := rfl
    rw [h32Nat, hReadVal, hExt]
    rw [smoke_step_word2 code 0 0x03 .sub (· - ·) hSubPrim hSubFam n (Jaune.Bytes.toU256 [1]) [] mem
      (gas - 262 - 3 - 3 - 3) _ (by omega) (by decide)]
    dsimp only
    rw [smoke_step_push1 code 0 0x20 [n - Jaune.Bytes.toU256 [1]] mem
      (gas - 262 - 3 - 3 - 3 - 3) _ (by omega) (by simp)]
    dsimp only
    rw [smoke_step_mstore code 0 (Jaune.Bytes.toU256 [0x20]) (n - Jaune.Bytes.toU256 [1]) [] mem
      (gas - 262 - 3 - 3 - 3 - 3 - 3) 3 _ hMemCost0.symm (by omega)]
    have h1 : Jaune.Bytes.toU256 [1] = 1 := rfl
    have hEq280 : gas - 262 - 3 - 3 - 3 - 3 - 3 - 3 = gas - 280 := by omega
    rw [h1, h32Nat, hEq280]
  conv => lhs; unfold evalWhileLoop
  simp only [smoke_padHidden, List.replicate_zero, List.append_nil]
  rw [smoke_glue_jumpdest [] mem gas τ (by omega)]
  dsimp only
  have hStrip1 : stripHiddenStack 0 (smokeMkState [] mem (gas - 1) τ) = smokeMkState [] mem (gas - 1) τ := by
    simpa only [List.replicate_zero, List.append_nil] using smoke_stripHidden 0 [] mem (gas - 1) τ
  rw [hStrip1, hCond]
  dsimp only
  simp only [smoke_padHidden, List.replicate_zero, List.append_nil]
  rw [smoke_glue_iszero code n [] mem (gas - 7) τ (by omega) (by decide)]
  dsimp only
  rw [smoke_glue_push2 [Jaune.U256.eqCheck n 0] mem (gas - 7 - 3) τ 0 (by omega) (by simp)]
  dsimp only
  rw [smoke_glue_jumpi 0 (Jaune.U256.eqCheck n 0) [] mem (gas - 7 - 3 - 3) τ (by omega)]
  dsimp only
  simp only [hNz, ↓reduceIte]
  have hEq23 : gas - 7 - 3 - 3 - 10 = gas - 23 := by omega
  rw [hEq23]
  have hStrip2 : stripHiddenStack 0 (smokeMkState [] mem (gas - 23) τ) = smokeMkState [] mem (gas - 23) τ := by
    simpa only [List.replicate_zero, List.append_nil] using smoke_stripHidden 0 [] mem (gas - 23) τ
  rw [hStrip2]
  have hBodyBoth :
      evalStmt smokeProg.fns (smokeTestContext code) 1 bodyS 0 (smokeMkState [] mem (gas - 23) τ) =
        .cont (smokeMkState [] (mem.write 32 (n - 1).toBytes) (gas - 280)
          (τ.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (acc + n))) := by
    simp only [bodyS, EvmDsl.seqList]
    conv => lhs; unfold evalStmt
    rw [hCall]
    dsimp only
    exact hDec
  rw [hBodyBoth]
  dsimp only
  simp only [smoke_padHidden, List.replicate_zero, List.append_nil]
  rw [smoke_glue_push2 [] _ (gas - 280) _ 0 (by omega) (by decide)]
  dsimp only
  rw [smoke_glue_jump 0 [] _ (gas - 280 - 3) _ (by omega)]
  dsimp only
  have hEq291 : gas - 280 - 3 - 8 = gas - 291 := by omega
  rw [hEq291]
  have hStrip3 : stripHiddenStack 0 (smokeMkState [] (mem.write 32 (n - 1).toBytes) (gas - 291)
      (τ.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (acc + n))) =
      smokeMkState [] (mem.write 32 (n - 1).toBytes) (gas - 291)
        (τ.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (acc + n)) := by
    simpa only [List.replicate_zero, List.append_nil] using smoke_stripHidden 0 [] _ (gas - 291) _
  rw [hStrip3]

private theorem smokeProg_eval_concrete (code : ByteArray) :
    ∃ sOut : Jaune.Frame.State,
      smokeProg.eval (smokeTestContext code) smokeInitState =
        .ok (.finished smokeExpectedDigest sOut) ∧
      sOut.machine.gasLeft > 0 := by
  let mem1 := Jaune.Memory.empty.write 32 (Jaune.Nat.toU256 3).toBytes
  let mem2 := mem1.write 32 (Jaune.Nat.toU256 2).toBytes
  let mem3 := mem2.write 32 (Jaune.Nat.toU256 1).toBytes
  let mem4 := mem3.write 32 (Jaune.Nat.toU256 0).toBytes
  let mem5 := mem4.write 0 (Jaune.Nat.toU256 6).toBytes
  let dWord : Jaune.U256 := Jaune.Bytes.keccak (Jaune.U256.toBytes (Jaune.Nat.toU256 6))
  let mem6 := mem5.write 64 dWord.toBytes
  let τ0 : Jaune.TransientStorage := .empty
  let τ1 := τ0.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (Jaune.Nat.toU256 3)
  let τ2 := τ1.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (Jaune.Nat.toU256 5)
  let τ3 := τ2.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (Jaune.Nat.toU256 6)
  have hSz1 : mem1.size = 64 := by
    rw [smoke_memory_write_32_size .empty 32 _ (by decide)]; decide
  have hSz2 : mem2.size = 64 := by
    rw [smoke_memory_write_32_size mem1 32 _ (by rw [hSz1]; decide), hSz1]; decide
  have hSz3 : mem3.size = 64 := by
    rw [smoke_memory_write_32_size mem2 32 _ (by rw [hSz2]; decide), hSz2]; decide
  have hSz4 : mem4.size = 64 := by
    rw [smoke_memory_write_32_size mem3 32 _ (by rw [hSz3]; decide), hSz3]; decide
  have hSz5 : mem5.size = 64 := by
    rw [smoke_memory_write_32_size mem4 0 _ (by rw [hSz4]; decide), hSz4]; decide
  have hSz6 : mem6.size = 96 := by
    rw [smoke_memory_write_32_size mem5 64 _ (by rw [hSz5]; decide), hSz5]; decide
  -- Step 1: initial `mstore 0x20 3`
  have hS1 :
      evalStmt smokeProg.fns (smokeTestContext code) 1
        (EvmDsl.mstore (EvmDsl.pushNat 0x20) (EvmDsl.pushNat 3)) 0 smokeInitState =
      .cont (smokeMkState [] mem1 1985 τ0) := by
    have hInit : smokeInitState = smokeMkState [] .empty 2000 τ0 := rfl
    rw [hInit]
    simp only [EvmDsl.mstore, EvmDsl.seqList, smoke_push3_def, smoke_push32_def, evalStmt]
    rw [smoke_step_push1 code 0 3 [] .empty 2000 τ0 (by decide) (by decide)]
    dsimp only
    rw [smoke_step_push1 code 0 0x20 [Jaune.Bytes.toU256 [3]] .empty 1997 τ0 (by decide) (by decide)]
    dsimp only
    rw [smoke_step_mstore code 0 (Jaune.Bytes.toU256 [0x20]) (Jaune.Bytes.toU256 [3]) [] .empty 1994 9 τ0
      (by decide) (by decide)]
    rfl
  -- Step 2: 3 iterations + exit of `whileNz` loop
  have hT0 : (τ0.getD smokeAddr .empty).get (Jaune.Nat.toU256 7) = 0 := rfl
  have hT1 : (τ1.getD smokeAddr .empty).get (Jaune.Nat.toU256 7) = Jaune.Nat.toU256 3 :=
    smoke_transient_get_set_self τ0 smokeAddr (Jaune.Nat.toU256 7) (Jaune.Nat.toU256 3)
  have hT2 : (τ2.getD smokeAddr .empty).get (Jaune.Nat.toU256 7) = Jaune.Nat.toU256 5 :=
    smoke_transient_get_set_self τ1 smokeAddr (Jaune.Nat.toU256 7) (Jaune.Nat.toU256 5)
  have hT3 : (τ3.getD smokeAddr .empty).get (Jaune.Nat.toU256 7) = Jaune.Nat.toU256 6 :=
    smoke_transient_get_set_self τ2 smokeAddr (Jaune.Nat.toU256 7) (Jaune.Nat.toU256 6)
  have hLoop :
      evalStmt smokeProg.fns (smokeTestContext code) 1
        (EvmStmt.whileNz (EvmDsl.eMload (EvmDsl.pushNat 0x20))
          (EvmDsl.seqList
            [ EvmStmt.callFn 0
            , EvmDsl.mstore (EvmDsl.pushNat 0x20)
                (EvmDsl.eSub (EvmDsl.eMload (EvmDsl.pushNat 0x20)) (EvmDsl.pushNat 1)) ]))
        0 (smokeMkState [] mem1 1985 τ0) =
      .cont (smokeMkState [] mem4 1088 τ3) := by
    unfold evalStmt
    have hFuel : (smokeMkState [] mem1 1985 τ0).machine.gasMeasure + 1 = 1982 + 4 := rfl
    rw [hFuel]
    have hIter1 := smoke_eval_loop_iter code mem1 (Jaune.Nat.toU256 3) 0 1985 τ0 hSz1
      (smoke_memory_read_write_32 .empty 32 _) hT0 (by decide) (by decide) (1982 + 3)
    have hIter2 := smoke_eval_loop_iter code mem2 (Jaune.Nat.toU256 2) (Jaune.Nat.toU256 3) 1694 τ1 hSz2
      (smoke_memory_read_write_32 mem1 32 _) hT1 (by decide) (by decide) (1982 + 2)
    have hIter3 := smoke_eval_loop_iter code mem3 (Jaune.Nat.toU256 1) (Jaune.Nat.toU256 5) 1403 τ2 hSz3
      (smoke_memory_read_write_32 mem2 32 _) hT2 (by decide) (by decide) (1982 + 1)
    rw [hIter1]
    have hStep1Eq :
        smokeMkState [] (mem1.write 32 (Jaune.Nat.toU256 3 - 1).toBytes) (1985 - 291)
          (τ0.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (0 + Jaune.Nat.toU256 3)) =
        smokeMkState [] mem2 1694 τ1 := rfl
    rw [hStep1Eq, hIter2]
    have hStep2Eq :
        smokeMkState [] (mem2.write 32 (Jaune.Nat.toU256 2 - 1).toBytes) (1694 - 291)
          (τ1.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (Jaune.Nat.toU256 3 + Jaune.Nat.toU256 2)) =
        smokeMkState [] mem3 1403 τ2 := rfl
    rw [hStep2Eq, hIter3]
    have hStep3Eq :
        smokeMkState [] (mem3.write 32 (Jaune.Nat.toU256 1 - 1).toBytes) (1403 - 291)
          (τ2.setStorageValue smokeAddr (Jaune.Nat.toU256 7) (Jaune.Nat.toU256 5 + Jaune.Nat.toU256 1)) =
        smokeMkState [] mem4 1112 τ3 := rfl
    rw [hStep3Eq]
    -- 4th check: `mload 0x20 = 0`, `iszero 0 = 1 ≠ 0` -> exits loop!
    unfold evalWhileLoop
    simp only [smoke_padHidden, List.replicate_zero, List.append_nil]
    rw [smoke_glue_jumpdest [] mem4 1112 τ3 (by decide)]
    dsimp only
    have hStrip0 : stripHiddenStack 0 (smokeMkState [] mem4 1111 τ3) = smokeMkState [] mem4 1111 τ3 := by
      simpa only [List.replicate_zero, List.append_nil] using smoke_stripHidden 0 [] mem4 1111 τ3
    rw [hStrip0]
    have hMem4Ext : (mem4.read 32 32).2 = mem4 :=
      smoke_memory_extend_eq mem4 32 (by rw [hSz4]; decide) (by omega)
    have hMem4Read : Jaune.Bytes.toU256 (mem4.read 32 32).1 = 0 := by
      rw [smoke_memory_read_write_32 mem3 32 (Jaune.Nat.toU256 0)]
      exact Jaune.U256.toU256_toBytes (Jaune.Nat.toU256 0)
    have hCond0 :
        evalStmt smokeProg.fns (smokeTestContext code) 1
          (EvmDsl.eMload (EvmDsl.pushNat 0x20)) 0 (smokeMkState [] mem4 1111 τ3) =
        .cont (smokeMkState [0] mem4 1105 τ3) := by
      simp only [EvmDsl.eMload, EvmDsl.unOp, smoke_push32_def, evalStmt]
      rw [smoke_step_push1 code 0 0x20 [] mem4 1111 τ3 (by decide) (by decide)]
      dsimp only
      rw [smoke_step_mload code 0 (Jaune.Bytes.toU256 [0x20]) [] mem4 1108 3 τ3
        (by rw [hSz4]; decide) (by decide) (by decide)]
      change StmtResult.cont (smokeMkState [Jaune.Bytes.toU256 (mem4.read 32 32).1] (mem4.read 32 32).2 1105 τ3) = _
      rw [hMem4Read, hMem4Ext]
    rw [hCond0]
    dsimp only
    simp only [smoke_padHidden, List.replicate_zero, List.append_nil]
    rw [smoke_glue_iszero code 0 [] mem4 1105 τ3 (by decide) (by decide)]
    dsimp only
    rw [smoke_glue_push2 [Jaune.U256.eqCheck 0 0] mem4 1102 τ3 0 (by decide) (by decide)]
    dsimp only
    rw [smoke_glue_jumpi 0 (Jaune.U256.eqCheck 0 0) [] mem4 1099 τ3 (by decide)]
    dsimp only
    have hIz1 : Jaune.U256.eqCheck 0 0 ≠ 0 := by decide
    simp only [hIz1, ↓reduceIte]
    rw [smoke_glue_jumpdest [] mem4 1089 τ3 (by decide)]
    dsimp only
    simpa only [List.replicate_zero, List.append_nil] using
      congrArg StmtResult.cont (smoke_stripHidden 0 [] mem4 1088 τ3)
  -- Step 3: `eq (tload 7) 6` + `ifNz` THEN branch + `mstore 0x00 6` + `mstore 0x40 (keccak 0 32)` + `return 0x40 32`
  have hTail :
      evalStmt smokeProg.fns (smokeTestContext code) 1
        (EvmStmt.seq (EvmDsl.eEq (EvmDsl.eTload (EvmDsl.pushNat 7)) (EvmDsl.pushNat 6))
          (EvmStmt.ifNz
            (EvmDsl.seqList
              [ EvmDsl.mstore (EvmDsl.pushNat 0x00) (EvmDsl.eTload (EvmDsl.pushNat 7))
              , EvmDsl.mstore (EvmDsl.pushNat 0x40) (EvmDsl.eKeccakMem (EvmDsl.pushNat 0x00) (EvmDsl.pushNat 32))
              , EvmDsl.seqList [EvmDsl.pushNat 32, EvmDsl.pushNat 0x40, .halt .returnOp] ])
            (EvmDsl.seqList [EvmDsl.pushNat 0, EvmDsl.pushNat 0, .halt .revertOp])))
        0 (smokeMkState [] mem4 1088 τ3) =
      .halt (.ok (.finished smokeExpectedDigest (smokeMkState [] (mem6.read 64 32).2 799 τ3))) := by
    have hEqPrim : primOpToNextOp (.coreOp 0x14) = some (.plain .eq) := by decide
    have hEqFam : Jaune.PlainOp.family .eq = .word (.binary Jaune.U256.eqCheck Jaune.Gas.veryLow) := rfl
    have hCheckEq :
        evalStmt smokeProg.fns (smokeTestContext code) 1
          (EvmDsl.eEq (EvmDsl.eTload (EvmDsl.pushNat 7)) (EvmDsl.pushNat 6))
          0 (smokeMkState [] mem4 1088 τ3) =
        .cont (smokeMkState [1] mem4 979 τ3) := by
      simp only [EvmDsl.eEq, EvmDsl.eTload, EvmDsl.binOp, EvmDsl.unOp, EvmDsl.seqList,
        smoke_push6_def, smoke_push7_def, evalStmt]
      rw [smoke_step_push1 code 0 6 [] mem4 1088 τ3 (by decide) (by decide)]
      dsimp only
      rw [smoke_step_push1 code 0 7 [Jaune.Bytes.toU256 [6]] mem4 1085 τ3 (by decide) (by decide)]
      dsimp only
      rw [smoke_step_tload code 0 (Jaune.Bytes.toU256 [7]) [Jaune.Bytes.toU256 [6]] mem4 1082 τ3
        (by decide) (by decide)]
      have h7 : Jaune.Bytes.toU256 [7] = Jaune.Nat.toU256 7 := rfl
      rw [h7, hT3]
      dsimp only
      rw [smoke_step_word2 code 0 0x14 .eq Jaune.U256.eqCheck hEqPrim hEqFam
        (Jaune.Nat.toU256 6) (Jaune.Bytes.toU256 [6]) [] mem4 982 τ3 (by decide) (by decide)]
      rfl
    have hThen :
        evalStmt smokeProg.fns (smokeTestContext code) 1
          (EvmDsl.seqList
            [ EvmDsl.mstore (EvmDsl.pushNat 0x00) (EvmDsl.eTload (EvmDsl.pushNat 7))
            , EvmDsl.mstore (EvmDsl.pushNat 0x40) (EvmDsl.eKeccakMem (EvmDsl.pushNat 0x00) (EvmDsl.pushNat 32))
            , EvmDsl.seqList [EvmDsl.pushNat 32, EvmDsl.pushNat 0x40, .halt .returnOp] ])
          0 (smokeMkState [] mem4 963 τ3) =
        .halt (.ok (.finished smokeExpectedDigest (smokeMkState [] (mem6.read 64 32).2 799 τ3))) := by
      simp only [EvmDsl.mstore, EvmDsl.eTload, EvmDsl.eKeccakMem, EvmDsl.unOp, EvmDsl.seqList,
        smoke_push0_def, smoke_push7_def, smoke_push32_def, smoke_push64_def, evalStmt]
      -- `mstore 0x00 (tload 7)` -> writes `6` at offset 0 (`mem5`, gas `963 -> 855`)
      rw [smoke_step_push1 code 0 7 [] mem4 963 τ3 (by decide) (by decide)]
      dsimp only
      rw [smoke_step_tload code 0 (Jaune.Bytes.toU256 [7]) [] mem4 960 τ3 (by decide) (by decide)]
      have h7 : Jaune.Bytes.toU256 [7] = Jaune.Nat.toU256 7 := rfl
      rw [h7, hT3]
      dsimp only
      rw [smoke_step_push0 code 0 [Jaune.Nat.toU256 6] mem4 860 τ3 (by decide) (by decide)]
      dsimp only
      rw [smoke_step_mstore code 0 0 (Jaune.Nat.toU256 6) [] mem4 858 3 τ3
        (by rw [hSz4]; decide) (by decide)]
      dsimp only
      have hM5Eq : smokeMkState [] (mem4.write (0 : Jaune.U256).toNat (Jaune.Nat.toU256 6).toBytes) (858 - 3) τ3 =
          smokeMkState [] mem5 855 τ3 := rfl
      rw [hM5Eq]
      -- `mstore 0x40 (keccak 0x00 32)` -> pushes `dWord`, writes `dWord.toBytes` at offset 64 (`mem6`, gas `855 -> 805`)
      rw [smoke_step_push1 code 0 32 [] mem5 855 τ3 (by decide) (by decide)]
      dsimp only
      rw [smoke_step_push0 code 0 [Jaune.Bytes.toU256 [32]] mem5 852 τ3 (by decide) (by decide)]
      dsimp only
      rw [smoke_step_keccak code 0 0 (Jaune.Bytes.toU256 [32]) [] mem5 850 36 τ3
        (by rw [hSz5]; decide) (by decide) (by decide)]
      dsimp only
      have h0Nat : (0 : Jaune.U256).toNat = 0 := rfl
      have h32Nat : (Jaune.Bytes.toU256 [32]).toNat = 32 := rfl
      have h814 : 850 - 36 = 814 := rfl
      have hMem5Read : (mem5.read 0 32).1 = (Jaune.Nat.toU256 6).toBytes :=
        smoke_memory_read_write_32 mem4 0 (Jaune.Nat.toU256 6)
      have hMem5Ext : (mem5.read 0 32).2 = mem5 :=
        smoke_memory_extend_eq mem5 0 (by rw [hSz5]; decide) (by omega)
      rw [h0Nat, h32Nat, hMem5Read, hMem5Ext, h814]
      rw [smoke_step_push1 code 0 0x40 [dWord] mem5 814 τ3 (by decide) (by decide)]
      dsimp only
      rw [smoke_step_mstore code 0 (Jaune.Bytes.toU256 [0x40]) dWord [] mem5 811 6 τ3
        (by rw [hSz5]; decide) (by decide)]
      dsimp only
      have hM6Eq : smokeMkState [] (mem5.write (Jaune.Bytes.toU256 [0x40]).toNat dWord.toBytes) (811 - 6) τ3 =
          smokeMkState [] mem6 805 τ3 := rfl
      rw [hM6Eq]
      -- `push 32; push 0x40; returnOp` -> returns `(mem6.read 64 32).1 = dWord.toBytes = smokeExpectedDigest` (`805 -> 799`)
      rw [smoke_step_push1 code 0 32 [] mem6 805 τ3 (by decide) (by decide)]
      dsimp only
      rw [smoke_step_push1 code 0 0x40 [Jaune.Bytes.toU256 [32]] mem6 802 τ3 (by decide) (by decide)]
      dsimp only
      rw [smoke_step_return code (Jaune.Bytes.toU256 [0x40]) (Jaune.Bytes.toU256 [32]) mem6 799 0 τ3
        (by rw [hSz6]; decide) (by decide)]
      have hMem6Read : (mem6.read 64 32).1 = smokeExpectedDigest :=
        smoke_memory_read_write_32 mem5 64 dWord
      change StmtResult.halt (.ok (.finished (mem6.read 64 32).1 (smokeMkState [] (mem6.read 64 32).2 799 τ3))) = _
      rw [hMem6Read]
    conv => lhs; unfold evalStmt
    rw [hCheckEq]
    dsimp only
    unfold evalStmt
    simp only [smoke_padHidden, List.replicate_zero, List.append_nil]
    rw [smoke_glue_iszero code 1 [] mem4 979 τ3 (by decide) (by decide)]
    dsimp only
    rw [smoke_glue_push2 [Jaune.U256.eqCheck 1 0] mem4 976 τ3 0 (by decide) (by decide)]
    dsimp only
    rw [smoke_glue_jumpi 0 (Jaune.U256.eqCheck 1 0) [] mem4 973 τ3 (by decide)]
    dsimp only
    have hIz0 : Jaune.U256.eqCheck 1 0 = 0 := rfl
    simp only [hIz0, ↓reduceIte]
    have hStripT : stripHiddenStack 0 (smokeMkState [] mem4 963 τ3) = smokeMkState [] mem4 963 τ3 := by
      simpa only [List.replicate_zero, List.append_nil] using smoke_stripHidden 0 [] mem4 963 τ3
    rw [hStripT, hThen]
  refine ⟨smokeMkState [] (mem6.read 64 32).2 799 τ3, ?_, by decide⟩
  unfold EvmProg.eval
  have hMain :
      evalStmt smokeProg.fns (smokeTestContext code) smokeProg.fns.size smokeProg.main 0 smokeInitState =
        .halt (.ok (.finished smokeExpectedDigest (smokeMkState [] (mem6.read 64 32).2 799 τ3))) := by
    have hSzFns : smokeProg.fns.size = 1 := rfl
    have hMainDef : smokeProg.main =
        EvmStmt.seq (EvmDsl.mstore (EvmDsl.pushNat 0x20) (EvmDsl.pushNat 3))
          (EvmStmt.seq
            (EvmStmt.whileNz (EvmDsl.eMload (EvmDsl.pushNat 0x20))
              (EvmDsl.seqList
                [ EvmStmt.callFn 0
                , EvmDsl.mstore (EvmDsl.pushNat 0x20)
                    (EvmDsl.eSub (EvmDsl.eMload (EvmDsl.pushNat 0x20)) (EvmDsl.pushNat 1)) ]))
            (EvmStmt.seq (EvmDsl.eEq (EvmDsl.eTload (EvmDsl.pushNat 7)) (EvmDsl.pushNat 6))
              (EvmStmt.ifNz
                (EvmDsl.seqList
                  [ EvmDsl.mstore (EvmDsl.pushNat 0x00) (EvmDsl.eTload (EvmDsl.pushNat 7))
                  , EvmDsl.mstore (EvmDsl.pushNat 0x40) (EvmDsl.eKeccakMem (EvmDsl.pushNat 0x00) (EvmDsl.pushNat 32))
                  , EvmDsl.seqList [EvmDsl.pushNat 32, EvmDsl.pushNat 0x40, .halt .returnOp] ])
                (EvmDsl.seqList [EvmDsl.pushNat 0, EvmDsl.pushNat 0, .halt .revertOp])))) := rfl
    rw [hSzFns, hMainDef]
    conv => lhs; unfold evalStmt
    rw [hS1]
    dsimp only
    conv => lhs; unfold evalStmt
    rw [hLoop]
    dsimp only
    exact hTail
  rw [hMain]

/-- `smokeProg` (a subroutine call, a loop, a conditional, transient storage, memory, `KECCAK256`,
`RETURN`) compiles, and its bytes run in `Jaune.Frame.run` to a normal finish with the digest
`smokeExpectedDigest` and gas left. -/
theorem jaune_compiled_tstore_loop_tooth :
    ∃ code : ByteArray,
      smokeProg.compile = .ok code ∧
      code.size > 0 ∧
      (∃ sOut : Jaune.Frame.State,
        Jaune.Frame.run ⟨0, smokeTestContext code, smokeInitState⟩ =
          .ok (.finished smokeExpectedDigest sOut) ∧
        sOut.machine.gasLeft > 0) ∧
      ∀ (f : Jaune.Frame) (s : Jaune.Frame.State),
        f.message.context.code = code → s.machine.stack = [] →
        (Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) =
          (smokeProg.eval f.message.context s >>= Jaune.settle f) := by
  have hCompOk : smokeProg.compile.isOk = true := by decide
  cases hComp : smokeProg.compile with
  | error _ => rw [hComp] at hCompOk; cases hCompOk
  | ok code =>
    have hCodeEq : code = (match smokeProg.compile with | .ok c => c | .error _ => ByteArray.empty) := by
      rw [hComp]
    have hSz : code.size > 0 := by
      rw [hCodeEq]
      decide
    obtain ⟨sEv, hEv, hGasEv⟩ := smokeProg_eval_concrete code
    have hObs :
        ExitObsEq
          (Jaune.Frame.run ⟨0, smokeTestContext code, smokeInitState⟩)
          (smokeProg.eval (smokeTestContext code) smokeInitState) :=
      evmCompile_sound_jaune_exit smokeProg code hComp (smokeTestContext code) rfl smokeInitState rfl
    have hConcrete :
        ∃ sOut : Jaune.Frame.State,
          Jaune.Frame.run ⟨0, smokeTestContext code, smokeInitState⟩ =
            .ok (.finished smokeExpectedDigest sOut) ∧
          sOut.machine.gasLeft > 0 := by
      rw [hEv] at hObs
      cases hRun : Jaune.Frame.run ⟨0, smokeTestContext code, smokeInitState⟩ with
      | error _ => rw [hRun] at hObs; exact False.elim hObs
      | ok exitRun =>
        cases exitRun with
        | finished outRun sRun =>
          rw [hRun] at hObs
          rcases hObs with ⟨hOutEq, hStObs⟩
          exact ⟨sRun, by rw [hOutEq], by rw [hStObs.gasLeft]; exact hGasEv⟩
        | _ => rw [hRun] at hObs; exact False.elim hObs
    exact ⟨code, rfl, hSz, hConcrete, fun f s hCode hEmpty => evmCompile_sound_jaune smokeProg code hComp f hCode s hEmpty⟩

end Dreggference.Evm
