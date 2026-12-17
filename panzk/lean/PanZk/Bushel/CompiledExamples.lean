import PanZk.Bushel.ClockPad
import PanZk.Bushel.Examples
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Bushel.CompiledExamples` — bushel operations through the generic compiler

`revoke` of `RevocationSetBushel` and the three operations of `TabEscrowBushel`, written as
`BushelProg`s. Each gets its `OpCert` from `progOpCert`: the per-operation proof is that
`BushelProg.run` computes the bushel's `step` on encodings, a statement about two pure functions.

`tabProg` is the only circuit of the tab escrow. Its argument words are the operation and what
the step reads of the verified call context: the caller, the principal the operation is done
for on this escrow, the first unit and the end of the slice of the caller's grant, and the
verified era. The circuit checks the escrow's
authority rules on those words; that the words come from a verified context is the host's
check, not the circuit's. A refused call returns `0` and leaves memory as it was; the circuit
does not output the refusal's reason. Its exit stores five of the ten cells
(`tab_written_cells`).

`rev_prog_fits`, `tab_prog_fits`, and `lp_fits` for the hand-written circuit of the liquidity
position: the emitted `WPRG` bytes of each circuit decode to the circuit.

`branchLoop`: an operation whose two branches cost different clocks. As written, its clock tells
the branches apart; padded to a bucket, every run ends at the same clock. -/

namespace PanZk.Bushel.Examples

open PanZk.Pancake PanZk.Pancake.Compile
open PanZk.Compile PanZk.Compile.Proc
open PanZk.Zkvm.WordCompile
open Dsig.Compiler.PanCatenaWeld Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-! ## `revoke` -/

/-- Two arguments (`limb`, `mask`) and the four limbs. -/
def revSg : ProgSig := ⟨2, 4, revBase⟩

/-- When `limb = i`: join `mask` into field `i` and accept. -/
def revArm (i : Nat) (k : BushelProg) : BushelProg :=
  .ite (.eq (.var 0) (.lit i)) (.block (.set (2 + i) (.or (.var (2 + i)) (.var 1))) .accept) k

def revProg : BushelProg := revArm 0 (revArm 1 (revArm 2 (revArm 3 .reject)))

theorem rev_prog_step (c : AuthCtx) (q : Unit) (s : RevState) (o : RevOp) :
    (revProg.run revSg (opEnv [BitVec.ofNat 64 o.limb.val, o.mask] [s 0, s 1, s 2, s 3])).1 =
      (RevocationSetBushel.step? c q s o).map fun r => [r.1 0, r.1 1, r.1 2, r.1 3] := by
  obtain ⟨⟨limb, hl⟩, mask⟩ := o
  show _ = some [revJoin s ⟨limb, hl⟩ mask 0, revJoin s ⟨limb, hl⟩ mask 1,
    revJoin s ⟨limb, hl⟩ mask 2, revJoin s ⟨limb, hl⟩ mask 3]
  match limb, hl with
  | 0, _ => simp [revProg, revArm, revSg, opEnv, BushelProg.run, BBody.run, BExp.eval, cellsOf,
      wordCmp, PanZk.Pancake.boolWord, binopW, revJoin, List.range_succ]
  | 1, _ => simp [revProg, revArm, revSg, opEnv, BushelProg.run, BBody.run, BExp.eval, cellsOf,
      wordCmp, PanZk.Pancake.boolWord, binopW, revJoin, List.range_succ]
  | 2, _ => simp [revProg, revArm, revSg, opEnv, BushelProg.run, BBody.run, BExp.eval, cellsOf,
      wordCmp, PanZk.Pancake.boolWord, binopW, revJoin, List.range_succ]
  | 3, _ => simp [revProg, revArm, revSg, opEnv, BushelProg.run, BBody.run, BExp.eval, cellsOf,
      wordCmp, PanZk.Pancake.boolWord, binopW, revJoin, List.range_succ]
  | n + 4, h => exact absurd h (by omega)

def revProgSrc : OpSource RevocationSetBushel :=
  progSrc RevocationSetBushel revSg .small revProg (fun s => [s 0, s 1, s 2, s 3])
    (fun r => [r.1 0, r.1 1, r.1 2, r.1 3]) (fun _ _ o => [BitVec.ofNat 64 o.limb.val, o.mask])

def revProgBody : Stmt := progBody revSg (padProg .small revProg)

theorem revProgCert : OpCert revProgSrc revProgBody :=
  progOpCert _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) rev_prog_step

theorem rev_prog_fits : (opCircuit revProgSrc revProgBody).FitsU32 :=
  revProgCert.fitsU32 (by bushel_counts)

/-! ## `tab` -/

def tabBase : Word := 8192#64

/-- The argument words of a call: the operation's tag and operand, then the caller, the principal
the operation is done for, the first unit of the slice of the caller's grant and the word one
past its last, and the verified era. -/
def tabArgs (c : AuthCtx) (o : TabOp) : List Word :=
  match o with
  | .settle tick =>
    [0#64, tick, c.caller, c.actsFor 0, c.grant.offset, c.sliceEnd, c.verifiedEra]
  | .roll e => [1#64, e, c.caller, c.actsFor 1, c.grant.offset, c.sliceEnd, c.verifiedEra]
  | .expire => [2#64, 0#64, c.caller, c.actsFor 2, c.grant.offset, c.sliceEnd, c.verifiedEra]

/-- Seven arguments (`tag x caller actor floor ceil era`, slots `0 .. 6`) and the cells `asset
budget grace expiry settled closed payer payee dAsset dDelta`, in slots `7 .. 16`. -/
def tabSg : ProgSig := ⟨7, 10, tabBase⟩

/-- Tag `0` settles up to the tick `x`, tag `1` rolls the expiry to `x`, tag `2` expires at the
verified era. Each arm checks authority first. A settlement must draw its units from the slice:
`floor ≤ settled` and `x ≤ ceil`. -/
def tabProg : BushelProg :=
  .ite (.eq (.var 0) (.lit 0))
    (.ite (.eq (.var 2) (.var 14))
      (.ite (.eq (.var 3) (.var 13))
        (.ite (.eq (.var 12) (.lit 0))
          (.ite (.ltu (.var 11) (.var 1))
            (.ite (.le (.var 1) (.var 8))
              (.ite (.le (.var 4) (.var 11))
                (.ite (.le (.var 1) (.var 5))
                  (.block (.seq (.set 15 (.var 7))
                    (.seq (.set 16 (.sub (.lit 0) (.sub (.var 1) (.var 11)))) (.set 11 (.var 1))))
                    .accept)
                  .reject)
                .reject)
              .reject)
            .reject)
          .reject)
        .reject)
      .reject)
    (.ite (.eq (.var 0) (.lit 1))
      (.ite (.eq (.var 3) (.var 13))
        (.ite (.eq (.var 12) (.lit 0))
          (.ite (.le (.var 10) (.var 1)) (.block (.set 10 (.var 1)) .accept) .reject)
          .reject)
        .reject)
      (.ite (.eq (.var 0) (.lit 2))
        (.ite (.eq (.var 3) (.var 13))
          (.ite (.eq (.var 12) (.lit 0))
            (.ite (.le (.var 10) (.var 6))
              (.ite (.le (.var 9) (.sub (.var 6) (.var 10)))
                (.block (.seq (.set 15 (.var 7))
                  (.seq (.set 16 (.sub (.lit 0) (.sub (.var 8) (.var 11)))) (.set 12 (.lit 1))))
                  .accept)
                .reject)
              .reject)
            .reject)
          .reject)
        .reject))

/-- **The exit stores five cells of ten.** `asset`, `budget`, `grace`, `payer` and `payee` are
assigned on no path, so their cells are never stored. -/
theorem tab_written_cells : writtenCells tabSg tabProg = [3, 4, 5, 8, 9] := by decide

/-- Evaluate `tabProg` on a symbolic state. -/
macro "tab_run" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [tabProg, tabSg, opEnv, BushelProg.run, BBody.run, BExp.eval, cellsOf, wordCmp,
      PanZk.Pancake.boolWord, binopW, tabStep, tabArgs, tabCells, deltaPort, List.range_succ,
      TabEscrowBushel, BushelSpec.step?, StepOutcome.toOption, -BitVec.toNat_sub, $ls,*])

theorem tab_prog_step (c : AuthCtx) (q : TabParams) (s : TabState) (o : TabOp) :
    (tabProg.run tabSg (opEnv (tabArgs c o) (tabCells s ++ [0#64, 0#64]))).1 =
      (TabEscrowBushel.step? c q s o).map fun r => tabCells r.1 ++ deltaPort r.2 := by
  obtain ⟨asset, budget, grace, expiry, settled, closed, payer, payee⟩ := s
  cases o with
  | settle tick =>
    by_cases h1 : c.caller = payee
    · by_cases h2 : c.actsFor 0 = payer
      · by_cases h3 : closed = 0#64
        · by_cases h4 : settled.toNat < tick.toNat
          · by_cases h5 : tick.toNat ≤ budget.toNat
            · by_cases h6 : c.grant.offset.toNat ≤ settled.toNat
              · by_cases h7 : tick.toNat ≤ c.sliceEnd.toNat
                · tab_run [h1, h2, h3, h4, h5, h6, h7, Nat.not_lt.mpr h5, Nat.not_lt.mpr h6,
                    Nat.not_lt.mpr h7]
                · tab_run [h1, h2, h3, h4, h5, h6, h7, Nat.not_lt.mpr h5, Nat.not_lt.mpr h6,
                    Nat.lt_of_not_le h7]
              · tab_run [h1, h2, h3, h4, h5, h6, Nat.not_lt.mpr h5, Nat.lt_of_not_le h6]
            · tab_run [h1, h2, h3, h4, h5, Nat.lt_of_not_le h5]
          · tab_run [h1, h2, h3, h4]
        · tab_run [h1, h2, h3]
      · tab_run [h1, h2]
    · tab_run [h1]
  | roll e =>
    by_cases h2 : c.actsFor 1 = payer
    · by_cases h3 : closed = 0#64
      · by_cases h4 : expiry.toNat ≤ e.toNat
        · tab_run [h2, h3, h4, Nat.not_lt.mpr h4]
        · tab_run [h2, h3, h4, Nat.lt_of_not_le h4]
      · tab_run [h2, h3]
    · tab_run [h2]
  | expire =>
    by_cases h2 : c.actsFor 2 = payer
    · by_cases h3 : closed = 0#64
      · by_cases h4 : expiry.toNat ≤ c.verifiedEra.toNat
        · by_cases h5 : grace.toNat ≤ (c.verifiedEra - expiry).toNat
          · tab_run [h2, h3, h4, h5, Nat.not_lt.mpr h4, Nat.not_lt.mpr h5]
          · tab_run [h2, h3, h4, h5, Nat.not_lt.mpr h4, Nat.lt_of_not_le h5]
        · tab_run [h2, h3, h4, Nat.lt_of_not_le h4]
      · tab_run [h2, h3]
    · tab_run [h2]

def tabProgSrc : OpSource TabEscrowBushel :=
  progSrc TabEscrowBushel tabSg .small tabProg (fun s => tabCells s ++ [0#64, 0#64])
    (fun r => tabCells r.1 ++ deltaPort r.2) (fun c _ o => tabArgs c o)

def tabProgBody : Stmt := progBody tabSg (padProg .small tabProg)

theorem tabProgCert : OpCert tabProgSrc tabProgBody :=
  progOpCert _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ => rfl)
    (fun r => by
      obtain ⟨s, ds⟩ := r
      match ds with
      | [] => rfl
      | [_] => rfl
      | _ :: _ :: _ => rfl)
    (fun _ _ o => by cases o <;> rfl) tab_prog_step

theorem tab_prog_fits : (opCircuit tabProgSrc tabProgBody).FitsU32 :=
  tabProgCert.fitsU32 (by bushel_counts)

/-- The `WPRG` v1 bytes of the tab escrow's circuit. -/
def tabWprg : ByteArray := encodeWordCircuitWprg (opCircuit tabProgSrc tabProgBody)

/-- **Every satisfying trace of the escrow's circuit obeys the authority rules.** If the trace
carries a call whose context does not authorize the operation, its returned word is `0` and its
memory ports hold the state unchanged. -/
theorem tab_circuit_refuses_unauthorized (c : AuthCtx) (q : TabParams) (s : TabState) (o : TabOp)
    (hun : ¬ tabAuthorized c s o) (tmp : List Word) (clock : Word)
    (htmp : tmp.length = tabProgSrc.ntmp) (hfuel : tabProgSrc.bucket.fuel ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : (opCircuit tabProgSrc tabProgBody).Sat w)
    (hin : ∀ i : Fin (nPortsP tabProgSrc.L),
      (w i.val).toNat = encodeP tabProgSrc.L (tabProgSrc.inSt c q s o tmp clock) i) :
    w ((opCircuit tabProgSrc tabProgBody).outputOffset + (nPorts tabProgSrc.L + 1)) = 0#64 ∧
    ∀ k, k < tabProgSrc.L.ncells →
      w ((opCircuit tabProgSrc tabProgBody).outputOffset + (tabProgSrc.L.nvars + k)) =
        (tabCells s ++ [0#64, 0#64]).getD k 0 :=
  bushel_wprg_sound_reject tabProgCert c q s o tmp clock htmp hfuel w hsat hin
    .unauthorizedCaller (tab_unauthorized_caller_refused c s o hun)

/-! ## The hand-written circuit of the liquidity position -/

/-- The counters fit from `stmtWordCost` of the entry statement (`entryWordRegion_wordCost_le`),
without folding the statement or building the region. -/
theorem lp_counts : CountsFit (opCircuit lpSrc lpBody) :=
  countsFit_of_counters _ (compileWordRegion_countersFit _
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left
      (entryWordRegion_wordCost_le _ _) _) _) (by decide +kernel)))

theorem lp_fits : (opCircuit lpSrc lpBody).FitsU32 := lpCert.fitsU32 lp_counts

/-! ## A branch whose clock leaks, and its padding -/

/-- One argument, one cell. -/
def loopSg : ProgSig := ⟨1, 1, 4096#64⟩

/-- When the argument is nonzero: add the loop counter to the cell twice, then accept. Otherwise
accept at once. The first branch takes two ticks, the second none. -/
def branchLoop : BushelProg :=
  .ite (.var 0)
    (.block (.forRange 2 (.set 1 (.add (.var 1) (.var 3)))) .accept)
    .accept

/-- As written, the clock tells the branches apart. -/
theorem branchLoop_leaks :
    (branchLoop.run loopSg (opEnv [1#64] [5#64])).2.2 ≠
      (branchLoop.run loopSg (opEnv [0#64] [5#64])).2.2 := by decide

/-- Both branches compute what they should: `5 + 0 + 1` and `5`. -/
theorem branchLoop_values :
    (branchLoop.run loopSg (opEnv [1#64] [5#64])).1 = some [6#64] ∧
      (branchLoop.run loopSg (opEnv [0#64] [5#64])).1 = some [5#64] := by decide

theorem branchLoop_synth : synthMaxTicks branchLoop = 3 := rfl

/-- Padded to the small bucket, every run on every input ends at `clock - 4`. -/
theorem branchLoop_padded_public (args₁ cells₁ tmp₁ args₂ cells₂ tmp₂ : List Word) (clock : Word)
    (ha₁ : args₁.length = 1) (hc₁ : cells₁.length = 1)
    (ht₁ : tmp₁.length = progTmp loopSg (padProg .small branchLoop))
    (ha₂ : args₂.length = 1) (hc₂ : cells₂.length = 1)
    (ht₂ : tmp₂.length = progTmp loopSg (padProg .small branchLoop)) (hcl : 4 ≤ clock.toNat) :
    (execEntry (progLayout loopSg (padProg .small branchLoop))
        (progBody loopSg (padProg .small branchLoop)) (progIn args₁ cells₁ tmp₁ clock)).m.clock =
      (execEntry (progLayout loopSg (padProg .small branchLoop))
        (progBody loopSg (padProg .small branchLoop)) (progIn args₂ cells₂ tmp₂ clock)).m.clock := by
  obtain ⟨_, _, h⟩ := padToBucket_exact_fuel_all_paths loopSg .small branchLoop _ rfl
  obtain ⟨h1, h2, _⟩ := h args₁ cells₁ tmp₁ args₂ cells₂ tmp₂ clock ha₁ hc₁ ht₁ ha₂ hc₂ ht₂ hcl
  rw [h1, h2]

/-- A program whose costliest path exceeds the bucket is refused. -/
theorem overBudget_refused :
    (padToBucket loopSg .small
      (.block (.forRange 5 .skip) .accept)).isNone = true := by decide

#assert_std_axioms revProgCert
#assert_std_axioms tabProgCert
#assert_std_axioms tab_prog_fits
#assert_std_axioms tab_circuit_refuses_unauthorized
#assert_std_axioms lp_fits
#assert_std_axioms branchLoop_padded_public

end PanZk.Bushel.Examples
