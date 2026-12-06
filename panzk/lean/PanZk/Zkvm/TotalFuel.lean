import PanZk.Zkvm.WordCompile
import PanZk.Zkvm.Events

/-! # Total Fuel-Metered Execution & Atomic State-Root Revert Soundness

`PanZk.Zkvm.WordCompile.word_compile_sound` proves partial correctness when `hokOut = 1#64`.
When a guest program exhausts its clock/fuel or traps (e.g., an out-of-bounds memory access),
`mexec` returns `ok = false` (`0#64` on the output `ok` port), so a partial-correctness verifier
requiring `hokOut = 1#64` cannot accept a proof of gas exhaustion.

This module removes that restriction and proves total soundness and completeness over all three
outcomes (`ExecOutcome.ok`, `ExecOutcome.outOfFuel`, `ExecOutcome.trap`) coupled with an atomic
256-bit state-root settlement multiplexer `settleRoot`:

* `crep_evaluate_total`: `Crep.evaluate p.toCrep cs` is total on every fragment statement `p : FStmt`.
* `crep_evaluate_memFree_no_error`: a well-formed `MemFree` statement never produces `some .Error`
  (only normal termination `none` or fuel exhaustion `some .TimeOut`).
* `word_compile_total_sound`: for ANY satisfying 64-bit word trace `w` of `compileWordCircuit L p`
  with valid initial state (`hokIn = 1#64`):
  1. If `outcomeOf ... w = .ok`, `Crep.evaluate` terminates normally in `.ok (none, ...)` matching
     the decoded output state of `mexec` and `settleRoot = postRoot`;
  2. If `outcomeOf ... w = .outOfFuel` or `.trap`, `(mexec L p true sIn).ok = false` (never
     fabricating a normal `.ok` completion; under `p.Fits sIn.clock.toNat`, `Crep.evaluate` ends in
     `some .TimeOut` or `some .Error`, and strictly `some .TimeOut` when `MemFree p`), and
     `settleRoot = preRoot` (atomic state revert).
* `word_compile_total_complete`: EVERY shaped initial state with `sIn.ok = true` — including
  out-of-fuel and trapping executions — admits a valid satisfying 64-bit word witness `w` for
  `compileWordCircuit L p`.
* `settleRootRows`, `settleRootRows_sound`, `settleRootRows_complete`: 5-row native `WordAndRow`
  gadget enforcing the 256-bit `settleRoot` multiplexer directly inside the word constraint system.
* Concrete positive and negative teeth for out-of-fuel execution, forged-`ok` rejection, and
  out-of-bounds memory trap reversion. -/

namespace PanZk.Zkvm.TotalFuel

open PanZk.Pancake PanZk.Compile PanZk.Zkvm PanZk.Zkvm.BinaryCircuit PanZk.Zkvm.WordCompile
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-! ## 1. Execution Outcomes & Atomic State-Root Settlement -/

/-- Total execution outcome of a fuel-metered guest program. -/
inductive ExecOutcome where
  | ok
  | outOfFuel
  | trap
  deriving DecidableEq, Repr

/-- Atomic 256-bit state-root settlement multiplexer: normal completion commits `postRoot`;
fuel exhaustion or trapping atomically reverts to `preRoot`. -/
def settleRoot (outcome : ExecOutcome) (preRoot postRoot : BitVec 256) : BitVec 256 :=
  match outcome with
  | .ok => postRoot
  | .outOfFuel | .trap => preRoot

@[simp] theorem settleRoot_ok (preRoot postRoot : BitVec 256) :
    settleRoot .ok preRoot postRoot = postRoot := rfl

@[simp] theorem settleRoot_outOfFuel (preRoot postRoot : BitVec 256) :
    settleRoot .outOfFuel preRoot postRoot = preRoot := rfl

@[simp] theorem settleRoot_trap (preRoot postRoot : BitVec 256) :
    settleRoot .trap preRoot postRoot = preRoot := rfl

/-- The `clock` port index in the flat port encoding `encode L s`. -/
def clockPort (L : Layout) : Fin (nPorts L) :=
  ⟨L.nvars + L.ncells, by simp [nPorts]⟩

/-- Decode the execution outcome from the `ok` and `clock` words of a word trace `w` for circuit `c`.
- Output `ok = 1#64` decodes to `.ok`.
- Output `ok = 0#64` with `clock = 0#64` or wrapped clock (`clkIn.toNat < clkOut.toNat`, caused by
  modular `0 - 1` underflow on a live fuel-exhausted loop check) decodes to `.outOfFuel`.
- Otherwise (`ok = 0#64` with non-zero, non-wrapped clock, such as an out-of-bounds memory trap,
  or any malformed `ok` word) decodes to `.trap`. -/
def outcomeOf (c : WordCircuit) (L : Layout) (w : Nat → BitVec 64) : ExecOutcome :=
  let okW := w (c.outputOffset + (okPort L).val)
  let clkIn := w (clockPort L).val
  let clkOut := w (c.outputOffset + (clockPort L).val)
  if okW = 1#64 then .ok
  else if okW = 0#64 && (clkOut = 0#64 || clkIn.toNat < clkOut.toNat) then .outOfFuel
  else .trap

theorem outcomeOf_eq_ok_iff (c : WordCircuit) (L : Layout) (w : Nat → BitVec 64) :
    outcomeOf c L w = .ok ↔ w (c.outputOffset + (okPort L).val) = 1#64 := by
  unfold outcomeOf
  dsimp only
  split
  · rename_i h; simp [h]
  · rename_i h
    split <;> simp [h]

theorem outcomeOf_ne_ok_cases (c : WordCircuit) (L : Layout) (w : Nat → BitVec 64)
    (h : outcomeOf c L w ≠ .ok) :
    outcomeOf c L w = .outOfFuel ∨ outcomeOf c L w = .trap := by
  cases ho : outcomeOf c L w
  · exact absurd ho h
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem settleRoot_of_ne_ok {outcome : ExecOutcome} (h : outcome ≠ .ok)
    (preRoot postRoot : BitVec 256) :
    settleRoot outcome preRoot postRoot = preRoot := by
  cases outcome
  · exact absurd rfl h
  · rfl
  · rfl

/-! ## 2. Port Extraction Lemmas on `encode` -/

theorem encode_okPort (L : Layout) (s : MSt) :
    encode L s (okPort L) = if s.ok then 1 else 0 := by
  simp only [encode, okPort]
  have h1 : ¬ (L.nvars + L.ncells + 1 < L.nvars) := by omega
  have h2 : ¬ (L.nvars + L.ncells + 1 < L.nvars + L.ncells) := by omega
  have h3 : ¬ (L.nvars + L.ncells + 1 = L.nvars + L.ncells) := by omega
  simp only [h1, h2, h3, ↓reduceIte]

theorem encode_clockPort (L : Layout) (s : MSt) :
    encode L s (clockPort L) = s.clock.toNat := by
  simp only [encode, clockPort]
  have h1 : ¬ (L.nvars + L.ncells < L.nvars) := by omega
  have h2 : ¬ (L.nvars + L.ncells < L.nvars + L.ncells) := by omega
  simp only [h1, h2, ↓reduceIte]

/-! ## 3. Totality & Trap-Freedom of `Crep.evaluate` on `FStmt` -/

private theorem crep_evaluate_total_aux :
    ∀ (k : Nat) (p : FStmt) (cs : CrepState), cs.clock ≤ k →
      ∃ r cs', Crep.evaluate p.toCrep cs = .ok (r, cs') := by
  intro k
  induction k with
  | zero =>
    intro p
    induction p with
    | skip =>
      intro cs _
      refine ⟨none, cs, ?_⟩
      simp only [FStmt.toCrep, Crep.evaluate]
    | assign i e =>
      intro cs _
      simp only [FStmt.toCrep, Crep.evaluate]
      cases Crep.eval cs e.toCrep with
      | none => exact ⟨some .Error, cs, rfl⟩
      | some v =>
        cases Pancake.lookup i cs.locals with
        | none => exact ⟨some .Error, cs, rfl⟩
        | some _ => exact ⟨none, { cs with locals := Pancake.insert i v cs.locals }, rfl⟩
    | store a v =>
      intro cs _
      simp only [FStmt.toCrep, Crep.evaluate]
      cases Crep.eval cs a.toCrep with
      | none => exact ⟨some .Error, cs, rfl⟩
      | some va =>
        cases va with
        | Word addr =>
          cases Crep.eval cs v.toCrep with
          | none => exact ⟨some .Error, cs, rfl⟩
          | some vv =>
            dsimp only
            cases Pancake.memStoreWord cs.memaddrs cs.memory addr vv with
            | none => exact ⟨some .Error, cs, rfl⟩
            | some mem' => exact ⟨none, { cs with memory := mem' }, rfl⟩
    | seq a b iha ihb =>
      intro cs hclk
      obtain ⟨r1, raw, h1⟩ := iha cs hclk
      simp only [FStmt.toCrep, Crep.evaluate, h1, bind, Except.bind]
      cases r1 with
      | none =>
        have hfix : (Crep.fixClock cs raw).clock ≤ 0 := by
          simp only [Crep.fixClock]; omega
        exact ihb (Crep.fixClock cs raw) hfix
      | some res => exact ⟨some res, Crep.fixClock cs raw, rfl⟩
    | ite c t e iht ihe =>
      intro cs hclk
      simp only [FStmt.toCrep, Crep.evaluate]
      cases Crep.eval cs c.toCrep with
      | none => exact ⟨some .Error, cs, rfl⟩
      | some vc =>
        cases vc with
        | Word w =>
          by_cases hnz : w != 0
          · simp only [hnz, ↓reduceIte]; exact iht cs hclk
          · simp only [hnz, Bool.false_eq_true, ↓reduceIte]; exact ihe cs hclk
    | «while» n c b _ =>
      intro cs hclk
      have hc0 : cs.clock = 0 := by omega
      simp only [FStmt.toCrep]
      rw [Crep.evaluate.eq_def]
      dsimp only
      cases Crep.eval cs c.toCrep with
      | none => exact ⟨some .Error, cs, rfl⟩
      | some vc =>
        cases vc with
        | Word w =>
          dsimp only
          by_cases hz : w == 0
          · simp only [hz, ↓reduceIte]; exact ⟨none, cs, rfl⟩
          · simp only [hz, Bool.false_eq_true, ↓reduceIte, hc0, beq_self_eq_true]
            exact ⟨some .TimeOut, Crep.emptyLocals cs, rfl⟩
  | succ k ihk =>
    intro p
    induction p with
    | skip =>
      intro cs _
      refine ⟨none, cs, ?_⟩
      simp only [FStmt.toCrep, Crep.evaluate]
    | assign i e =>
      intro cs _
      simp only [FStmt.toCrep, Crep.evaluate]
      cases Crep.eval cs e.toCrep with
      | none => exact ⟨some .Error, cs, rfl⟩
      | some v =>
        cases Pancake.lookup i cs.locals with
        | none => exact ⟨some .Error, cs, rfl⟩
        | some _ => exact ⟨none, { cs with locals := Pancake.insert i v cs.locals }, rfl⟩
    | store a v =>
      intro cs _
      simp only [FStmt.toCrep, Crep.evaluate]
      cases Crep.eval cs a.toCrep with
      | none => exact ⟨some .Error, cs, rfl⟩
      | some va =>
        cases va with
        | Word addr =>
          cases Crep.eval cs v.toCrep with
          | none => exact ⟨some .Error, cs, rfl⟩
          | some vv =>
            dsimp only
            cases Pancake.memStoreWord cs.memaddrs cs.memory addr vv with
            | none => exact ⟨some .Error, cs, rfl⟩
            | some mem' => exact ⟨none, { cs with memory := mem' }, rfl⟩
    | seq a b iha ihb =>
      intro cs hclk
      obtain ⟨r1, raw, h1⟩ := iha cs hclk
      simp only [FStmt.toCrep, Crep.evaluate, h1, bind, Except.bind]
      cases r1 with
      | none =>
        have hfix : (Crep.fixClock cs raw).clock ≤ k + 1 := by
          simp only [Crep.fixClock]; omega
        exact ihb (Crep.fixClock cs raw) hfix
      | some res => exact ⟨some res, Crep.fixClock cs raw, rfl⟩
    | ite c t e iht ihe =>
      intro cs hclk
      simp only [FStmt.toCrep, Crep.evaluate]
      cases Crep.eval cs c.toCrep with
      | none => exact ⟨some .Error, cs, rfl⟩
      | some vc =>
        cases vc with
        | Word w =>
          by_cases hnz : w != 0
          · simp only [hnz, ↓reduceIte]; exact iht cs hclk
          · simp only [hnz, Bool.false_eq_true, ↓reduceIte]; exact ihe cs hclk
    | «while» n c b _ =>
      intro cs hclk
      simp only [FStmt.toCrep]
      rw [Crep.evaluate.eq_def]
      dsimp only
      cases Crep.eval cs c.toCrep with
      | none => exact ⟨some .Error, cs, rfl⟩
      | some vc =>
        cases vc with
        | Word w =>
          dsimp only
          by_cases hz : w == 0
          · simp only [hz, ↓reduceIte]; exact ⟨none, cs, rfl⟩
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            by_cases hc0 : cs.clock == 0
            · simp only [hc0, ↓reduceIte]; exact ⟨some .TimeOut, Crep.emptyLocals cs, rfl⟩
            · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
              have hdec : (Crep.decClock cs).clock ≤ k := by
                simp only [Crep.decClock]
                have hne : cs.clock ≠ 0 := by simpa using hc0
                omega
              obtain ⟨r1, raw, h1⟩ := ihk b (Crep.decClock cs) hdec
              simp only [h1, bind, Except.bind]
              have hfix : (Crep.fixClock (Crep.decClock cs) raw).clock ≤ k := by
                simp only [Crep.fixClock]; omega
              cases r1 with
              | none =>
                simpa only [FStmt.toCrep] using ihk (.while n c b) (Crep.fixClock (Crep.decClock cs) raw) hfix
              | some res =>
                cases res with
                | Continue =>
                  simpa only [FStmt.toCrep] using ihk (.while n c b) (Crep.fixClock (Crep.decClock cs) raw) hfix
                | Break => exact ⟨none, Crep.fixClock (Crep.decClock cs) raw, rfl⟩
                | Return v => exact ⟨some (.Return v), Crep.fixClock (Crep.decClock cs) raw, rfl⟩
                | Exception e => exact ⟨some (.Exception e), Crep.fixClock (Crep.decClock cs) raw, rfl⟩
                | TimeOut => exact ⟨some .TimeOut, Crep.fixClock (Crep.decClock cs) raw, rfl⟩
                | FinalFFI f => exact ⟨some (.FinalFFI f), Crep.fixClock (Crep.decClock cs) raw, rfl⟩
                | Error => exact ⟨some .Error, Crep.fixClock (Crep.decClock cs) raw, rfl⟩

/-- `Crep.evaluate` is total on every fragment statement `p : FStmt` (never returns `.error`). -/
theorem crep_evaluate_total (p : FStmt) (cs : CrepState) :
    ∃ r cs', Crep.evaluate p.toCrep cs = .ok (r, cs') :=
  crep_evaluate_total_aux cs.clock p cs (Nat.le_refl _)

/-- Every declared variable `0 .. L.nvars - 1` is bound to a word in `cs.locals`. -/
def LocalsReady (L : Layout) (cs : CrepState) : Prop :=
  ∀ i : Nat, i < L.nvars → ∃ w : Word, Pancake.lookup i cs.locals = some (.Word w)

private theorem lookup_insert_nat (i j : Nat) (v : WordLab) :
    ∀ (xs : List (Nat × WordLab)),
      Pancake.lookup j (Pancake.insert i v xs) =
        if j == i then some v else Pancake.lookup j xs
  | [] => by
    simp only [Pancake.insert, Pancake.lookup]
  | (k, u) :: rest => by
    simp only [Pancake.insert]
    by_cases hik : i == k
    · simp only [hik, ↓reduceIte, Pancake.lookup]
      have heq : i = k := by simpa using hik
      subst heq
      split <;> rfl
    · simp only [hik, Bool.false_eq_true, ↓reduceIte, Pancake.lookup]
      by_cases hjk : j == k
      · have hji : (j == i) = false := by
          have hj : j = k := by simpa using hjk
          have hi : i ≠ k := by simpa using hik
          simp [hj, hi.symm]
        simp only [hjk, hji, ↓reduceIte, Bool.false_eq_true]
      · simp only [hjk, Bool.false_eq_true, ↓reduceIte]
        exact lookup_insert_nat i j v rest

private theorem localsReady_insert {L : Layout} {cs : CrepState} (h : LocalsReady L cs)
    (i : Nat) (w : Word) :
    LocalsReady L { cs with locals := Pancake.insert i (.Word w) cs.locals } := by
  intro j hj
  simp only [lookup_insert_nat]
  by_cases hji : j == i
  · exact ⟨w, by simp [hji]⟩
  · simpa [hji] using h j hj

theorem localsReady_toCrep (L : Layout) (amb : CrepState) (s : MSt) (hs : s.Shaped L) :
    LocalsReady L (s.toCrep amb L.base) := by
  intro i hi
  exact ⟨s.vars.getD i 0, lookup_var amb L.base s i (by simpa [hs.1] using hi)⟩

private theorem crep_eval_memFree (L : Layout) (cs : CrepState) (hl : LocalsReady L cs) :
    ∀ e : FExp, e.WF L → MemFreeE e → ∃ w : Word, Crep.eval cs e.toCrep = some (.Word w)
  | .const w, _, _ => ⟨w, rfl⟩
  | .var i, hwf, _ => hl i hwf
  | .load _, _, hmf => hmf.elim
  | .op o a b, hwf, hmf => by
    obtain ⟨wa, ha⟩ := crep_eval_memFree L cs hl a hwf.1 hmf.1
    obtain ⟨wb, hb⟩ := crep_eval_memFree L cs hl b hwf.2 hmf.2
    refine ⟨binopW o wa wb, ?_⟩
    simp only [FExp.toCrep, Crep.eval, Crep.evalList, ha, hb, bind, Option.bind, List.map,
      wordOp_pair]
  | .mul a b, hwf, hmf => by
    obtain ⟨wa, ha⟩ := crep_eval_memFree L cs hl a hwf.1 hmf.1
    obtain ⟨wb, hb⟩ := crep_eval_memFree L cs hl b hwf.2 hmf.2
    refine ⟨wa * wb, ?_⟩
    simp only [FExp.toCrep, Crep.eval, Crep.evalList, ha, hb, bind, Option.bind, List.map,
      Pancake.wordMul]
  | .cmp c a b, hwf, hmf => by
    obtain ⟨wa, ha⟩ := crep_eval_memFree L cs hl a hwf.1 hmf.1
    obtain ⟨wb, hb⟩ := crep_eval_memFree L cs hl b hwf.2 hmf.2
    refine ⟨Pancake.boolWord (Pancake.wordCmp c wa wb), ?_⟩
    simp only [FExp.toCrep, Crep.eval, ha, hb, bind, Option.bind]
  | .shift sh a n, hwf, hmf => by
    obtain ⟨wa, ha⟩ := crep_eval_memFree L cs hl a hwf.2 hmf
    refine ⟨shiftW sh wa n, ?_⟩
    simp only [FExp.toCrep, Crep.eval, ha, bind, Option.bind, wordShift_lt sh wa n hwf.1]

private theorem crep_evaluate_memFree_aux (L : Layout) :
    ∀ (k : Nat) (p : FStmt) (cs : CrepState), cs.clock ≤ k →
      p.WF L → MemFree p → LocalsReady L cs →
      ∀ (r : Option CrepResult) (cs' : CrepState),
        Crep.evaluate p.toCrep cs = .ok (r, cs') →
        (r = none ∧ LocalsReady L cs') ∨ r = some .TimeOut := by
  intro k
  induction k with
  | zero =>
    intro p
    induction p with
    | skip =>
      intro cs _ _ _ hl r cs' h
      simp only [FStmt.toCrep, Crep.evaluate, Except.ok.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.1.symm, h.2 ▸ hl⟩
    | assign i e =>
      intro cs _ hwf hmf hl r cs' h
      obtain ⟨w, hw⟩ := crep_eval_memFree L cs hl e hwf.2 hmf
      obtain ⟨_, hloc⟩ := hl i hwf.1
      simp only [FStmt.toCrep, Crep.evaluate, hw, hloc, Except.ok.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.1.symm, h.2 ▸ localsReady_insert hl i w⟩
    | store _ _ =>
      intro _ _ _ hmf; exact hmf.elim
    | seq a b iha ihb =>
      intro cs hclk hwf hmf hl r cs' h
      obtain ⟨r1, raw, h1⟩ := crep_evaluate_total a cs
      simp only [FStmt.toCrep, Crep.evaluate, h1, bind, Except.bind] at h
      rcases iha cs hclk hwf.1 hmf.1 hl r1 raw h1 with ⟨rfl, hlr⟩ | rfl
      · have hfix : (Crep.fixClock cs raw).clock ≤ 0 := by simp only [Crep.fixClock]; omega
        exact ihb (Crep.fixClock cs raw) hfix hwf.2 hmf.2 hlr r cs' h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact Or.inr h.1.symm
    | ite c t e iht ihe =>
      intro cs hclk hwf hmf hl r cs' h
      obtain ⟨w, hw⟩ := crep_eval_memFree L cs hl c hwf.1 hmf.1
      simp only [FStmt.toCrep, Crep.evaluate, hw] at h
      by_cases hnz : w != 0
      · simp only [hnz, ↓reduceIte] at h
        exact iht cs hclk hwf.2.1 hmf.2.1 hl r cs' h
      · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
        exact ihe cs hclk hwf.2.2 hmf.2.2 hl r cs' h
    | «while» n c b _ =>
      intro cs hclk hwf hmf hl r cs' h
      have hc0 : cs.clock = 0 := by omega
      obtain ⟨w, hw⟩ := crep_eval_memFree L cs hl c hwf.1 hmf.1
      simp only [FStmt.toCrep] at h
      rw [Crep.evaluate.eq_def] at h
      simp only [hw] at h
      by_cases hz : w == 0
      · simp only [hz, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        exact Or.inl ⟨h.1.symm, h.2 ▸ hl⟩
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, hc0, beq_self_eq_true, Except.ok.injEq,
          Prod.mk.injEq] at h
        exact Or.inr h.1.symm
  | succ k ihk =>
    intro p
    induction p with
    | skip =>
      intro cs _ _ _ hl r cs' h
      simp only [FStmt.toCrep, Crep.evaluate, Except.ok.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.1.symm, h.2 ▸ hl⟩
    | assign i e =>
      intro cs _ hwf hmf hl r cs' h
      obtain ⟨w, hw⟩ := crep_eval_memFree L cs hl e hwf.2 hmf
      obtain ⟨_, hloc⟩ := hl i hwf.1
      simp only [FStmt.toCrep, Crep.evaluate, hw, hloc, Except.ok.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.1.symm, h.2 ▸ localsReady_insert hl i w⟩
    | store _ _ =>
      intro _ _ _ hmf; exact hmf.elim
    | seq a b iha ihb =>
      intro cs hclk hwf hmf hl r cs' h
      obtain ⟨r1, raw, h1⟩ := crep_evaluate_total a cs
      simp only [FStmt.toCrep, Crep.evaluate, h1, bind, Except.bind] at h
      rcases iha cs hclk hwf.1 hmf.1 hl r1 raw h1 with ⟨rfl, hlr⟩ | rfl
      · have hfix : (Crep.fixClock cs raw).clock ≤ k + 1 := by simp only [Crep.fixClock]; omega
        exact ihb (Crep.fixClock cs raw) hfix hwf.2 hmf.2 hlr r cs' h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact Or.inr h.1.symm
    | ite c t e iht ihe =>
      intro cs hclk hwf hmf hl r cs' h
      obtain ⟨w, hw⟩ := crep_eval_memFree L cs hl c hwf.1 hmf.1
      simp only [FStmt.toCrep, Crep.evaluate, hw] at h
      by_cases hnz : w != 0
      · simp only [hnz, ↓reduceIte] at h
        exact iht cs hclk hwf.2.1 hmf.2.1 hl r cs' h
      · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
        exact ihe cs hclk hwf.2.2 hmf.2.2 hl r cs' h
    | «while» n c b _ =>
      intro cs hclk hwf hmf hl r cs' h
      obtain ⟨w, hw⟩ := crep_eval_memFree L cs hl c hwf.1 hmf.1
      simp only [FStmt.toCrep] at h
      rw [Crep.evaluate.eq_def] at h
      simp only [hw] at h
      by_cases hz : w == 0
      · simp only [hz, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        exact Or.inl ⟨h.1.symm, h.2 ▸ hl⟩
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hc0 : cs.clock == 0
        · simp only [hc0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          exact Or.inr h.1.symm
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at h
          have hdec : (Crep.decClock cs).clock ≤ k := by
            simp only [Crep.decClock]
            have hne : cs.clock ≠ 0 := by simpa using hc0
            omega
          obtain ⟨r1, raw, h1⟩ := crep_evaluate_total b (Crep.decClock cs)
          simp only [h1, bind, Except.bind] at h
          rcases ihk b (Crep.decClock cs) hdec hwf.2 hmf.2 hl r1 raw h1 with ⟨rfl, hlr⟩ | rfl
          · have hfix : (Crep.fixClock (Crep.decClock cs) raw).clock ≤ k := by
              simp only [Crep.fixClock]; omega
            exact ihk (.while n c b) (Crep.fixClock (Crep.decClock cs) raw) hfix hwf hmf hlr r cs' h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            exact Or.inr h.1.symm

/-- A well-formed memory-free statement never produces `some .Error` in `Crep.evaluate`: it either
terminates normally (`none`) or exhausts its clock (`some .TimeOut`). -/
theorem crep_evaluate_memFree_no_error (L : Layout) (amb : CrepState) (p : FStmt) (s : MSt)
    (hwf : p.WF L) (hmf : MemFree p) (hs : s.Shaped L)
    (r : Option CrepResult) (cs' : CrepState)
    (h : Crep.evaluate p.toCrep (s.toCrep amb L.base) = .ok (r, cs')) :
    r = none ∨ r = some .TimeOut := by
  rcases crep_evaluate_memFree_aux L _ p (s.toCrep amb L.base) (Nat.le_refl _) hwf hmf
      (localsReady_toCrep L amb s hs) r cs' h with ⟨hr, _⟩ | hr
  · exact Or.inl hr
  · exact Or.inr hr

/-- Exact classification of `mexec ... .ok = false` under `p.Fits s.clock.toNat`: `Crep.evaluate`
terminates in `some .TimeOut` or `some .Error` (never `none`). -/
theorem mexec_false_crep_non_ok (L : Layout) (amb : CrepState) (p : FStmt) (s : MSt)
    (hwf : p.WF L) (hs : s.Shaped L) (hok : s.ok = true) (hfit : p.Fits s.clock.toNat)
    (hfalse : (mexec L p true s).ok = false) :
    ∃ cs',
      Crep.evaluate p.toCrep (s.toCrep amb L.base) = .ok (some .TimeOut, cs') ∨
      Crep.evaluate p.toCrep (s.toCrep amb L.base) = .ok (some .Error, cs') := by
  obtain ⟨r, cs', hev⟩ := crep_evaluate_total p (s.toCrep amb L.base)
  rcases mexec_classify L amb p s hwf hs hok hfit r cs' hev with ⟨htrue, _⟩ | rfl | rfl
  · rw [hfalse] at htrue; cases htrue
  · exact ⟨cs', Or.inr hev⟩
  · exact ⟨cs', Or.inl hev⟩

/-- For a memory-free statement under `p.Fits s.clock.toNat`, `(mexec L p true s).ok = false`
implies `Crep.evaluate` strictly terminates in `some .TimeOut`. -/
theorem mexec_false_memFree_timeout (L : Layout) (amb : CrepState) (p : FStmt) (s : MSt)
    (hwf : p.WF L) (hmf : MemFree p) (hs : s.Shaped L) (hok : s.ok = true)
    (hfit : p.Fits s.clock.toNat) (hfalse : (mexec L p true s).ok = false) :
    ∃ cs', Crep.evaluate p.toCrep (s.toCrep amb L.base) = .ok (some .TimeOut, cs') := by
  obtain ⟨cs', hto | herr⟩ := mexec_false_crep_non_ok L amb p s hwf hs hok hfit hfalse
  · exact ⟨cs', hto⟩
  · rcases crep_evaluate_memFree_no_error L amb p s hwf hmf hs (some .Error) cs' herr with h | h <;>
      cases h

/-! ## 4. Total Soundness & Completeness of `compileWordCircuit` -/

/-- Output-word extraction from any satisfying trace of `compileWordCircuit L p` with `hokIn = 1`. -/
theorem word_compile_outputs (L : Layout) (p : FStmt) (hwf : p.WF L) (hb : p.BoundsWord)
    (w : Nat → BitVec 64) (hsat : (compileWordCircuit L p).Sat w)
    (hokIn : w (okPort L).val = 1#64) :
    let ins := fun i : Fin (nPorts L) => (w i.val).toNat
    let outs := fun j : Fin (nPorts L) => (w ((compileWordCircuit L p).outputOffset + j.val)).toNat
    outs = encode L (mexec L p true (decodeState L ins)) := by
  let ins : Fin (nPorts L) → Nat := fun i => (w i.val).toNat
  let outs : Fin (nPorts L) → Nat := fun j => (w ((compileWordCircuit L p).outputOffset + j.val)).toNat
  let sIn := decodeState L ins
  have hshaped := decodeState_shaped L ins
  obtain ⟨hlt, hOut⟩ := word_region_eval (fragRegion L p) (fragRegion_isWord L p hwf hb) w hsat
  have hokInNat : ins (okPort L) = 1 := by simp [ins, hokIn]
  have henc : encode L sIn = ins := encode_decodeState L ins hlt (Or.inr hokInNat)
  have heval := fragRegion_eval L p sIn hshaped hwf hb
  rw [henc] at heval
  funext j
  rw [← heval]
  exact hOut j

/-- **Total Fuel & State-Revert Soundness (`word_compile_total_sound`).**
For ANY satisfying 64-bit word trace `w` of `compileWordCircuit L p` with valid initial state
(`hokIn = 1#64`) and arbitrary 256-bit `preRoot`, `postRoot`:
1. The circuit outputs equal `encode L (mexec L p true sIn)` unconditionally.
2. If `outcomeOf (compileWordCircuit L p) L w = .ok`, then `Crep.evaluate` terminates normally in
   `.ok (none, (decodeState L outs).toCrep amb L.base)` matching the exact post-state of `mexec`
   AND `settleRoot` commits `postRoot`.
3. If `outcomeOf (compileWordCircuit L p) L w` is `.outOfFuel` or `.trap`, then
   `(mexec L p true sIn).ok = false` (never fabricating a normal `.ok` state),
   `settleRoot` provably equals `preRoot` (atomic state revert), AND whenever
   `p.Fits sIn.clock.toNat`, `Crep.evaluate` terminates in `some .TimeOut` or `some .Error`
   (strictly `some .TimeOut` whenever `MemFree p`). -/
theorem word_compile_total_sound (L : Layout) (amb : CrepState) (p : FStmt)
    (hwf : p.WF L) (hb : p.BoundsWord) (w : Nat → BitVec 64)
    (hsat : (compileWordCircuit L p).Sat w)
    (hokIn : w (okPort L).val = 1#64)
    (preRoot postRoot : BitVec 256) :
    let c := compileWordCircuit L p
    let ins := fun i : Fin (nPorts L) => (w i.val).toNat
    let outs := fun j : Fin (nPorts L) => (w (c.outputOffset + j.val)).toNat
    let sIn := decodeState L ins
    let outcome := outcomeOf c L w
    outs = encode L (mexec L p true sIn) ∧
    (outcome = .ok →
      (mexec L p true sIn).ok = true ∧
      Crep.evaluate p.toCrep (sIn.toCrep amb L.base) =
        .ok (none, (decodeState L outs).toCrep amb L.base) ∧
      settleRoot outcome preRoot postRoot = postRoot) ∧
    ((outcome = .outOfFuel ∨ outcome = .trap) →
      (mexec L p true sIn).ok = false ∧
      settleRoot outcome preRoot postRoot = preRoot ∧
      (p.Fits sIn.clock.toNat →
        ∃ cs',
          Crep.evaluate p.toCrep (sIn.toCrep amb L.base) = .ok (some .TimeOut, cs') ∨
          Crep.evaluate p.toCrep (sIn.toCrep amb L.base) = .ok (some .Error, cs')) ∧
      (MemFree p → p.Fits sIn.clock.toNat →
        ∃ cs', Crep.evaluate p.toCrep (sIn.toCrep amb L.base) = .ok (some .TimeOut, cs'))) := by
  let c := compileWordCircuit L p
  let ins : Fin (nPorts L) → Nat := fun i => (w i.val).toNat
  let outs : Fin (nPorts L) → Nat := fun j => (w (c.outputOffset + j.val)).toNat
  let sIn := decodeState L ins
  let outcome := outcomeOf c L w
  have hwords : outs = encode L (mexec L p true sIn) :=
    word_compile_outputs L p hwf hb w hsat hokIn
  have hokEq : outs (okPort L) = if (mexec L p true sIn).ok then 1 else 0 := by
    rw [hwords, encode_okPort]
  have hsInOk : sIn.ok = true := by
    have hltOk : L.nvars + L.ncells + 1 < nPorts L := by simp [nPorts]
    have hwOk : w (L.nvars + L.ncells + 1) = 1#64 := hokIn
    simp only [sIn, decodeState, portWord, hltOk, ↓reduceDIte, ins, hwOk]
    decide
  refine ⟨hwords, ?_, ?_⟩
  · intro hok
    have hokOut : w (c.outputOffset + (okPort L).val) = 1#64 :=
      (outcomeOf_eq_ok_iff c L w).mp hok
    have hmok : (mexec L p true sIn).ok = true := by
      have h1 : outs (okPort L) = 1 := by simp [outs, hokOut]
      rw [hokEq] at h1
      cases hm : (mexec L p true sIn).ok
      · simp [hm] at h1
      · rfl
    refine ⟨hmok, word_compile_sound L amb p hwf hb w hsat hokIn hokOut, ?_⟩
    rw [hok]; rfl
  · intro hfail
    have hne : outcome ≠ .ok := by
      rcases hfail with h | h <;> simp [outcome, c, h]
    have hokOutNe : w (c.outputOffset + (okPort L).val) ≠ 1#64 :=
      fun heq => hne ((outcomeOf_eq_ok_iff c L w).mpr heq)
    have hmfalse : (mexec L p true sIn).ok = false := by
      cases hm : (mexec L p true sIn).ok
      · rfl
      · exfalso
        rw [hm] at hokEq
        have h1 : (w (c.outputOffset + (okPort L).val)).toNat = 1 := by simpa [outs] using hokEq
        exact hokOutNe (BitVec.eq_of_toNat_eq h1)
    refine ⟨hmfalse, settleRoot_of_ne_ok hne preRoot postRoot, ?_, ?_⟩
    · intro hfit
      exact mexec_false_crep_non_ok L amb p sIn hwf (decodeState_shaped L ins) hsInOk hfit hmfalse
    · intro hmf hfit
      exact mexec_false_memFree_timeout L amb p sIn hwf hmf (decodeState_shaped L ins) hsInOk
        hfit hmfalse

/-- **Total Fuel & Revert Completeness (`word_compile_total_complete`).**
For ANY shaped initial state `sIn` with `sIn.ok = true` — including executions that exhaust fuel
or trap with `(mexec L p true sIn).ok = false` — there exists a valid satisfying 64-bit word trace
`w` of `compileWordCircuit L p` with `hokIn = 1#64`, exact post-state words matching `mexec`,
exact outcome polarity, and exact `settleRoot`. -/
theorem word_compile_total_complete (L : Layout) (p : FStmt)
    (hwf : p.WF L) (hb : p.BoundsWord) (sIn : MSt)
    (hs : sIn.Shaped L) (hokIn : sIn.ok = true)
    (preRoot postRoot : BitVec 256) :
    let c := compileWordCircuit L p
    ∃ w : Nat → BitVec 64,
      (∀ i : Fin (nPorts L), (w i.val).toNat = encode L sIn i) ∧
      w (okPort L).val = 1#64 ∧
      c.Sat w ∧
      (∀ j : Fin (nPorts L), (w (c.outputOffset + j.val)).toNat = encode L (mexec L p true sIn) j) ∧
      (outcomeOf c L w = .ok ↔ (mexec L p true sIn).ok = true) ∧
      settleRoot (outcomeOf c L w) preRoot postRoot =
        if (mexec L p true sIn).ok then postRoot else preRoot := by
  let insBV : Fin (nPorts L) → BitVec 64 := fun i => BitVec.ofNat 64 (encode L sIn i)
  obtain ⟨w, hIn, hSat, hOut⟩ := word_region_complete (fragRegion L p) (fragRegion_isWord L p hwf hb) insBV
  have hInNat : ∀ i : Fin (nPorts L), (w i.val).toNat = encode L sIn i := fun i => by
    rw [hIn i, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simpa [W64] using encode_lt L sIn i)
  have hokW : w (okPort L).val = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [hInNat (okPort L), encode_okPort, hokIn]
    rfl
  have hOutNat : ∀ j : Fin (nPorts L),
      (w ((compileWordCircuit L p).outputOffset + j.val)).toNat = encode L (mexec L p true sIn) j := by
    intro j
    have hfun : (fun i : Fin (nPorts L) => (insBV i).toNat) = encode L sIn := by
      funext i
      rw [← hIn i]
      exact hInNat i
    change (w ((compileWordRegion (fragRegion L p)).outputOffset + j.val)).toNat = _
    rw [hOut j, hfun, fragRegion_eval L p sIn hs hwf hb]
  have houtIff : outcomeOf (compileWordCircuit L p) L w = .ok ↔ (mexec L p true sIn).ok = true := by
    rw [outcomeOf_eq_ok_iff]
    constructor
    · intro h1
      have hn := hOutNat (okPort L)
      rw [h1, encode_okPort] at hn
      cases hm : (mexec L p true sIn).ok
      · simp [hm] at hn
      · rfl
    · intro hm
      apply BitVec.eq_of_toNat_eq
      rw [hOutNat (okPort L), encode_okPort, hm]
      rfl
  have hsettle : settleRoot (outcomeOf (compileWordCircuit L p) L w) preRoot postRoot =
      if (mexec L p true sIn).ok then postRoot else preRoot := by
    cases hm : (mexec L p true sIn).ok
    · have hne : outcomeOf (compileWordCircuit L p) L w ≠ .ok := by
        intro hok
        have htrue := houtIff.mp hok
        rw [hm] at htrue
        cases htrue
      simp [settleRoot_of_ne_ok hne]
    · have hok : outcomeOf (compileWordCircuit L p) L w = .ok := houtIff.mpr hm
      simp [hok]
  exact ⟨w, hInNat, hokW, hSat, hOutNat, houtIff, hsettle⟩

/-! ## 5. Native 5-Row `WordAndRow` 256-Bit State-Root Settlement Gadget -/

/-- Extract the `k`-th little-endian 64-bit limb (`k ∈ {0, 1, 2, 3}`) of a 256-bit root. -/
def limb64 (r : BitVec 256) (k : Fin 4) : BitVec 64 :=
  BitVec.ofNat 64 (r.toNat / 2 ^ (64 * k.val))

/-- Pack four little-endian 64-bit limbs into a 256-bit state root. -/
def pack256 (l0 l1 l2 l3 : BitVec 64) : BitVec 256 :=
  BitVec.ofNat 256 (l0.toNat + 2^64 * l1.toNat + 2^128 * l2.toNat + 2^192 * l3.toNat)

theorem pack256_limbs (r : BitVec 256) :
    pack256 (limb64 r ⟨0, by decide⟩) (limb64 r ⟨1, by decide⟩)
      (limb64 r ⟨2, by decide⟩) (limb64 r ⟨3, by decide⟩) = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [pack256, limb64, BitVec.toNat_ofNat]
  have hlt : r.toNat < 2 ^ 256 := r.isLt
  omega

/-- Five `WordAndRow`s implementing the 256-bit atomic settlement mux
`settled = if ok = 1 then post else pre`:
- Row 0: `Add64Eq mask ok 0#64` (forces `mask = -ok`: `allOnes 64` when `ok = 1`, `0#64` when `ok = 0`);
- Rows 1..4: `(mask &&& (post_k ^^^ pre_k)) ^^^ pre_k ^^^ settled_k = 0#64` for `k = 0, 1, 2, 3`. -/
def settleRootRows (okWire maskWire preBase postBase settledBase : Nat) : List WordAndRow :=
  let rowMask : WordAndRow :=
    { a := WordLin.xor (WordLin.shift okWire (.sll 1)) (WordLin.const 0#64)
      b := WordLin.xor (WordLin.shift maskWire (.sll 1)) (WordLin.const 0#64)
      c := WordLin.xor (WordLin.xor (WordLin.shift maskWire (.sll 1)) (WordLin.shift okWire (.sll 1)))
             (WordLin.xor (WordLin.word maskWire) (WordLin.word okWire)) }
  let mkLimb (k : Nat) : WordAndRow :=
    { a := WordLin.word maskWire
      b := WordLin.xor (WordLin.word (postBase + k)) (WordLin.word (preBase + k))
      c := WordLin.xor (WordLin.word (preBase + k)) (WordLin.word (settledBase + k)) }
  [rowMask, mkLimb 0, mkLimb 1, mkLimb 2, mkLimb 3]

private theorem mask_from_add_zero {ok mask : BitVec 64}
    (hbool : ok = 0#64 ∨ ok = 1#64) (hadd : mask + ok = 0#64) :
    mask = if ok = 1#64 then BitVec.allOnes 64 else 0#64 := by
  rcases hbool with rfl | rfl
  · simp only [BitVec.add_zero] at hadd
    simpa using hadd
  · have hsub : mask = 0#64 - 1#64 := by
      calc mask = (mask + 1#64) - 1#64 := by
              rw [BitVec.add_sub_cancel]
        _ = 0#64 - 1#64 := by rw [hadd]
    rw [hsub]; decide

/-- Soundness of the 5-row `settleRootRows` gadget: for any boolean `ok` wire (`0#64` or `1#64`)
and any satisfying assignment to the 5 rows, the packed `settled` limbs equal
`settleRoot outcome preRoot postRoot`. -/
theorem settleRootRows_sound (okWire maskWire preBase postBase settledBase : Nat)
    (w : Nat → BitVec 64)
    (hbool : w okWire = 0#64 ∨ w okWire = 1#64)
    (hsat : ∀ r ∈ settleRootRows okWire maskWire preBase postBase settledBase, r.Sat w)
    (outcome : ExecOutcome) (hout : outcome = .ok ↔ w okWire = 1#64) :
    pack256 (w settledBase) (w (settledBase + 1)) (w (settledBase + 2)) (w (settledBase + 3)) =
    settleRoot outcome
      (pack256 (w preBase) (w (preBase + 1)) (w (preBase + 2)) (w (preBase + 3)))
      (pack256 (w postBase) (w (postBase + 1)) (w (postBase + 2)) (w (postBase + 3))) := by
  let rowMask : WordAndRow :=
    { a := WordLin.xor (WordLin.shift okWire (.sll 1)) (WordLin.const 0#64)
      b := WordLin.xor (WordLin.shift maskWire (.sll 1)) (WordLin.const 0#64)
      c := WordLin.xor (WordLin.xor (WordLin.shift maskWire (.sll 1)) (WordLin.shift okWire (.sll 1)))
             (WordLin.xor (WordLin.word maskWire) (WordLin.word okWire)) }
  have hrow0 : rowMask.Sat w := hsat rowMask (by simp [settleRootRows, rowMask])
  have haddEq : Add64Eq (w maskWire) (w okWire) 0#64 := by
    unfold Add64Eq
    unfold WordAndRow.Sat at hrow0
    simp only [rowMask, WordLin.eval_xor, WordLin.eval_shift, WordLin.eval_const, WordLin.eval_word,
      ShiftOp.eval] at hrow0
    have hs1 : ∀ v : BitVec 64, (if (1 : UInt8).toNat ≥ 64 then 0#64 else v <<< (1 : UInt8).toNat) = v <<< 1 := by
      intro v; rfl
    simp only [hs1, BitVec.xor_zero] at hrow0 ⊢
    rw [BitVec.shiftLeft_xor_distrib]
    rw [← BitVec.xor_assoc] at hrow0
    exact hrow0
  have hadd : w maskWire + w okWire = 0#64 := (add64_sound haddEq).symm
  have hmask : w maskWire = if w okWire = 1#64 then BitVec.allOnes 64 else 0#64 :=
    mask_from_add_zero hbool hadd
  have hlimb : ∀ k ∈ ([0, 1, 2, 3] : List Nat),
      w (settledBase + k) = if w okWire = 1#64 then w (postBase + k) else w (preBase + k) := by
    intro k hk
    have hrowk : ({ a := WordLin.word maskWire,
                    b := WordLin.xor (WordLin.word (postBase + k)) (WordLin.word (preBase + k)),
                    c := WordLin.xor (WordLin.word (preBase + k)) (WordLin.word (settledBase + k)) } :
                  WordAndRow).Sat w := by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hsat _ (by simp [settleRootRows])
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact hsat _ (by simp [settleRootRows])
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact hsat _ (by simp [settleRootRows])
          · rcases List.mem_cons.mp hk with rfl | hk
            · exact hsat _ (by simp [settleRootRows])
            · cases hk
    unfold WordAndRow.Sat at hrowk
    simp only [WordLin.eval_word, WordLin.eval_xor, hmask] at hrowk
    by_cases h1 : w okWire = 1#64
    · simp only [h1, ↓reduceIte, BitVec.allOnes_and] at hrowk ⊢
      rw [← BitVec.xor_assoc, BitVec.xor_assoc (w (postBase + k)), BitVec.xor_self,
        BitVec.xor_zero] at hrowk
      exact (BitVec.xor_eq_zero_iff.mp hrowk).symm
    · simp only [h1, ↓reduceIte, BitVec.zero_and, BitVec.zero_xor] at hrowk ⊢
      exact (BitVec.xor_eq_zero_iff.mp hrowk).symm
  have hl0 := hlimb 0 (by simp)
  have hl1 := hlimb 1 (by simp)
  have hl2 := hlimb 2 (by simp)
  have hl3 := hlimb 3 (by simp)
  simp only [Nat.add_zero] at hl0
  by_cases hok : outcome = .ok
  · have hw1 : w okWire = 1#64 := hout.mp hok
    simp only [hok, settleRoot_ok, hw1, ↓reduceIte] at hl0 hl1 hl2 hl3 ⊢
    rw [hl0, hl1, hl2, hl3]
  · have hw0 : w okWire ≠ 1#64 := fun heq => hok (hout.mpr heq)
    simp only [settleRoot_of_ne_ok hok, hw0, ↓reduceIte] at hl0 hl1 hl2 hl3 ⊢
    rw [hl0, hl1, hl2, hl3]

/-- Completeness of `settleRootRows`: setting `mask = if ok = 1 then allOnes else 0` and
`settled_k = if ok = 1 then post_k else pre_k` satisfies all 5 `WordAndRow`s. -/
theorem settleRootRows_complete (okWire maskWire preBase postBase settledBase : Nat)
    (w : Nat → BitVec 64)
    (hbool : w okWire = 0#64 ∨ w okWire = 1#64)
    (hmask : w maskWire = if w okWire = 1#64 then BitVec.allOnes 64 else 0#64)
    (hset : ∀ k < 4, w (settledBase + k) = if w okWire = 1#64 then w (postBase + k) else w (preBase + k)) :
    ∀ r ∈ settleRootRows okWire maskWire preBase postBase settledBase, r.Sat w := by
  intro r hr
  have hlimbSat : ∀ k < 4,
      ({ a := WordLin.word maskWire,
         b := WordLin.xor (WordLin.word (postBase + k)) (WordLin.word (preBase + k)),
         c := WordLin.xor (WordLin.word (preBase + k)) (WordLin.word (settledBase + k)) } : WordAndRow).Sat w := by
    intro k hk
    unfold WordAndRow.Sat
    simp only [WordLin.eval_word, WordLin.eval_xor, hmask, hset k hk]
    by_cases h1 : w okWire = 1#64
    · simp only [h1, ↓reduceIte, BitVec.allOnes_and]
      rw [← BitVec.xor_assoc, BitVec.xor_assoc (w (postBase + k)), BitVec.xor_self, BitVec.xor_zero,
        BitVec.xor_self]
    · simp only [h1, ↓reduceIte, BitVec.zero_and, BitVec.xor_self]
  simp only [settleRootRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · unfold WordAndRow.Sat
    simp only [WordLin.eval_xor, WordLin.eval_shift, WordLin.eval_const, WordLin.eval_word,
      ShiftOp.eval, BitVec.xor_zero, hmask]
    rcases hbool with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  · exact hlimbSat 0 (by decide)
  · exact hlimbSat 1 (by decide)
  · exact hlimbSat 2 (by decide)
  · exact hlimbSat 3 (by decide)

/-! ## 6. Concrete Positive & Negative Teeth -/

/-- Simple 1-variable, 1-cell layout for total fuel and trap teeth. -/
def toothFuelLayout : Layout := { nvars := 1, ncells := 1, base := 0#64 }

/-- An infinite loop bounded at `2` iterations: with `clock = 1`, it strictly exhausts fuel. -/
def toothLoopProg : FStmt := .while 2 (.const 1#64) .skip

/-- An out-of-bounds memory store to address `64` (outside cell 0 at `base = 0`). -/
def toothOobStoreProg : FStmt := .store (.const 64#64) (.const 42#64)

/-- Initial state with `clock = 1` and `ok = true`. -/
def toothFuelState : MSt := { vars := [0#64], mem := [0#64], clock := 1#64, ok := true }

/-- Initial state with ample fuel (`clock = 10`) for testing a non-fuel trap. -/
def toothTrapState : MSt := { vars := [0#64], mem := [0#64], clock := 10#64, ok := true }

theorem toothLoopProg_wf : toothLoopProg.WF toothFuelLayout := by
  simp [toothLoopProg, FStmt.WF, FExp.WF]

theorem toothLoopProg_boundsWord : toothLoopProg.BoundsWord := by
  simp [toothLoopProg, FStmt.BoundsWord, W64]

theorem toothLoopProg_memFree : MemFree toothLoopProg := by
  simp [toothLoopProg, MemFree, MemFreeE]

theorem toothOobStoreProg_wf : toothOobStoreProg.WF toothFuelLayout := by
  simp [toothOobStoreProg, FStmt.WF, FExp.WF]

theorem toothOobStoreProg_boundsWord : toothOobStoreProg.BoundsWord := by
  simp [toothOobStoreProg, FStmt.BoundsWord]

/-- **Positive tooth (out-of-fuel witness existence + atomic revert):**
With `clock = 1`, `toothLoopProg` runs out of fuel, admits a valid satisfying word witness `w` for
`compileWordCircuit toothFuelLayout toothLoopProg` with `outcomeOf = .outOfFuel`, matches
`Crep.evaluate = .ok (some .TimeOut, _)`, and reverts `settleRoot` to `preRoot`. -/
theorem tooth_out_of_fuel_honest_witness (amb : CrepState) (preRoot postRoot : BitVec 256) :
    let c := compileWordCircuit toothFuelLayout toothLoopProg
    ∃ w : Nat → BitVec 64,
      (∀ i : Fin (nPorts toothFuelLayout), (w i.val).toNat = encode toothFuelLayout toothFuelState i) ∧
      c.Sat w ∧
      outcomeOf c toothFuelLayout w = .outOfFuel ∧
      settleRoot (outcomeOf c toothFuelLayout w) preRoot postRoot = preRoot ∧
      ∃ cs', Crep.evaluate toothLoopProg.toCrep
        (toothFuelState.toCrep amb toothFuelLayout.base) = .ok (some .TimeOut, cs') := by
  have hs : toothFuelState.Shaped toothFuelLayout := by
    simp [toothFuelState, toothFuelLayout, MSt.Shaped]
  obtain ⟨w, hIn, _, hSat, hOut, _, _⟩ :=
    word_compile_total_complete toothFuelLayout toothLoopProg toothLoopProg_wf
      toothLoopProg_boundsWord toothFuelState hs rfl preRoot postRoot
  have hmexec_ok : (mexec toothFuelLayout toothLoopProg true toothFuelState).ok = false := by
    decide
  have hmexec_clk : (mexec toothFuelLayout toothLoopProg true toothFuelState).clock = BitVec.allOnes 64 := by
    decide
  have hokW : w ((compileWordCircuit toothFuelLayout toothLoopProg).outputOffset + (okPort toothFuelLayout).val) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [hOut (okPort toothFuelLayout), encode_okPort, hmexec_ok]
    rfl
  have hclkIn : w (clockPort toothFuelLayout).val = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [hIn (clockPort toothFuelLayout), encode_clockPort]
    rfl
  have hclkOut : w ((compileWordCircuit toothFuelLayout toothLoopProg).outputOffset + (clockPort toothFuelLayout).val) =
      BitVec.allOnes 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [hOut (clockPort toothFuelLayout), encode_clockPort, hmexec_clk]
  have hout : outcomeOf (compileWordCircuit toothFuelLayout toothLoopProg) toothFuelLayout w = .outOfFuel := by
    unfold outcomeOf
    rw [hokW, hclkIn, hclkOut]
    decide
  have hfit : toothLoopProg.Fits toothFuelState.clock.toNat := by
    simp [toothLoopProg, toothFuelState, FStmt.Fits]
  have hto := mexec_false_memFree_timeout toothFuelLayout amb toothLoopProg toothFuelState
    toothLoopProg_wf toothLoopProg_memFree hs rfl hfit hmexec_ok
  exact ⟨w, hIn, hSat, hout, by rw [hout]; rfl, hto⟩

/-- **Negative tooth (forged `ok` on out-of-fuel run rejected):**
No satisfying word trace on `toothFuelState` can forge `outcomeOf = .ok` (`hokOut = 1#64`). -/
theorem tooth_out_of_fuel_forged_ok_rejected (w : Nat → BitVec 64)
    (hIn : ∀ i : Fin (nPorts toothFuelLayout), (w i.val).toNat = encode toothFuelLayout toothFuelState i)
    (hforge : outcomeOf (compileWordCircuit toothFuelLayout toothLoopProg) toothFuelLayout w = .ok) :
    ¬ (compileWordCircuit toothFuelLayout toothLoopProg).Sat w := by
  intro hsat
  have hokIn : w (okPort toothFuelLayout).val = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [hIn (okPort toothFuelLayout), encode_okPort]
    rfl
  have hwords := word_compile_outputs toothFuelLayout toothLoopProg toothLoopProg_wf
    toothLoopProg_boundsWord w hsat hokIn
  have hdec : decodeState toothFuelLayout (fun i : Fin (nPorts toothFuelLayout) => (w i.val).toNat) =
      toothFuelState := by
    have hfun : (fun i : Fin (nPorts toothFuelLayout) => (w i.val).toNat) =
        encode toothFuelLayout toothFuelState := funext hIn
    rw [hfun]
    have hs : toothFuelState.Shaped toothFuelLayout := by
      simp [toothFuelState, toothFuelLayout, MSt.Shaped]
    obtain ⟨hv, hm, hc⟩ := decodeState_encode toothFuelLayout toothFuelState hs
    cases hst : decodeState toothFuelLayout (encode toothFuelLayout toothFuelState) with
    | mk vs ms clk ok =>
      simp only [hst] at hv hm hc
      have hok : ok = true := by
        have hok' : (decodeState toothFuelLayout (encode toothFuelLayout toothFuelState)).ok = true := by
          simp only [decodeState, toothFuelState]
          decide
        simpa [hst] using hok'
      simp only [toothFuelState] at hv hm hc ⊢
      rw [hv, hm, hc, hok]
  have hokOut : w ((compileWordCircuit toothFuelLayout toothLoopProg).outputOffset + (okPort toothFuelLayout).val) = 1#64 :=
    (outcomeOf_eq_ok_iff _ _ _).mp hforge
  have h1 : (w ((compileWordCircuit toothFuelLayout toothLoopProg).outputOffset + (okPort toothFuelLayout).val)).toNat =
      encode toothFuelLayout (mexec toothFuelLayout toothLoopProg true toothFuelState) (okPort toothFuelLayout) := by
    have h := congrFun hwords (okPort toothFuelLayout)
    simpa [hdec] using h
  rw [hokOut, encode_okPort] at h1
  have hmexec_ok : (mexec toothFuelLayout toothLoopProg true toothFuelState).ok = false := by decide
  rw [hmexec_ok] at h1
  exact absurd h1 (by decide)

/-- **Positive tooth (out-of-bounds store trap reverts atomically):**
With ample fuel (`clock = 10`), an out-of-bounds store admits a satisfying word trace with
`outcomeOf = .trap` and `settleRoot = preRoot`. -/
theorem tooth_trap_oob_store_witness (preRoot postRoot : BitVec 256) :
    let c := compileWordCircuit toothFuelLayout toothOobStoreProg
    ∃ w : Nat → BitVec 64,
      (∀ i : Fin (nPorts toothFuelLayout), (w i.val).toNat = encode toothFuelLayout toothTrapState i) ∧
      c.Sat w ∧
      outcomeOf c toothFuelLayout w = .trap ∧
      settleRoot (outcomeOf c toothFuelLayout w) preRoot postRoot = preRoot := by
  have hs : toothTrapState.Shaped toothFuelLayout := by
    simp [toothTrapState, toothFuelLayout, MSt.Shaped]
  obtain ⟨w, hIn, _, hSat, hOut, _, _⟩ :=
    word_compile_total_complete toothFuelLayout toothOobStoreProg toothOobStoreProg_wf
      toothOobStoreProg_boundsWord toothTrapState hs rfl preRoot postRoot
  have hmexec_ok : (mexec toothFuelLayout toothOobStoreProg true toothTrapState).ok = false := by
    decide
  have hmexec_clk : (mexec toothFuelLayout toothOobStoreProg true toothTrapState).clock = 10#64 := by
    decide
  have hokW : w ((compileWordCircuit toothFuelLayout toothOobStoreProg).outputOffset + (okPort toothFuelLayout).val) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [hOut (okPort toothFuelLayout), encode_okPort, hmexec_ok]
    rfl
  have hclkIn : w (clockPort toothFuelLayout).val = 10#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [hIn (clockPort toothFuelLayout), encode_clockPort]
    rfl
  have hclkOut : w ((compileWordCircuit toothFuelLayout toothOobStoreProg).outputOffset + (clockPort toothFuelLayout).val) = 10#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [hOut (clockPort toothFuelLayout), encode_clockPort, hmexec_clk]
  have hout : outcomeOf (compileWordCircuit toothFuelLayout toothOobStoreProg) toothFuelLayout w = .trap := by
    unfold outcomeOf
    rw [hokW, hclkIn, hclkOut]
    decide
  exact ⟨w, hIn, hSat, hout, by rw [hout]; rfl⟩

/-! ## 7. Axiom Hygiene Verification -/

/-- info: 'PanZk.Zkvm.TotalFuel.word_compile_total_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms word_compile_total_sound

/-- info: 'PanZk.Zkvm.TotalFuel.word_compile_total_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms word_compile_total_complete

/-- info: 'PanZk.Zkvm.TotalFuel.settleRootRows_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms settleRootRows_sound

/-- info: 'PanZk.Zkvm.TotalFuel.settleRootRows_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms settleRootRows_complete

end PanZk.Zkvm.TotalFuel
