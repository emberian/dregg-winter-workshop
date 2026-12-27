import Dsig.Logic.WfsSingleCircuit

/-! # Size of the single-rank circuit

Each emission step adds a fixed number of words and constraints. The table
length is the least power of two that is at least 2 and the number of rules.
-/

namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
set_option autoImplicit false

/-- Positive literal occurrences of a program. -/
def positiveLiterals (P : GroundProgram) : Nat := (P.rules.map fun r => r.pos.length).sum

/-- Negated literal occurrences of a program. -/
def negativeLiterals (P : GroundProgram) : Nat := (P.rules.map fun r => r.neg.length).sum

/-- `s'` has `w` more words and `c` more constraints than `s`. -/
private def Adds (s s' : RuleEmitState) (w c : Nat) : Prop :=
  s'.nextWord = s.nextWord + w ∧ s'.rows.length = s.rows.length + c

private theorem andFold_adds (xs : List SlabLin) (init : SlabLin) (s : RuleEmitState) :
    Adds s (emitAndFold xs init s).2 xs.length xs.length := by
  induction xs generalizing init s with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨hw, hc⟩ := ih (SlabLin.word s.nextWord)
      ((s.alloc.2).push ⟨init, x, SlabLin.word s.nextWord⟩)
    simp only [RuleEmitState.alloc, RuleEmitState.push, List.length_append, List.length_cons,
      List.length_nil] at hw hc
    simp only [Adds, emitAndFold, RuleEmitState.alloc, RuleEmitState.push, List.length_cons]
    omega

private theorem posFold_adds (h vT vS : Nat) (l : List Nat) (acc : List Nat × RuleEmitState) :
    Adds acc.2 (l.foldl (emitPosLit h vT vS) acc).2 (4 * l.length) (8 * l.length) ∧
    (l.foldl (emitPosLit h vT vS) acc).1.length = acc.1.length + l.length := by
  induction l generalizing acc with
  | nil => exact ⟨⟨rfl, rfl⟩, rfl⟩
  | cons b l ih =>
    obtain ⟨⟨hw, hc⟩, hb⟩ := ih (emitPosLit h vT vS acc b)
    simp only [emitPosLit, RuleEmitState.alloc, RuleEmitState.push, List.length_append,
      List.length_cons, List.length_nil] at hw hc hb
    simp only [Adds, List.foldl_cons, List.length_cons, emitPosLit, RuleEmitState.alloc,
      RuleEmitState.push]
    omega

private theorem negFold_adds (h vT vS : Nat) (l : List Nat) (acc : List Nat × RuleEmitState) :
    Adds acc.2 (l.foldl (emitNegLit h vT vS) acc).2 (2 * l.length) (5 * l.length) ∧
    (l.foldl (emitNegLit h vT vS) acc).1.length = acc.1.length + l.length := by
  induction l generalizing acc with
  | nil => exact ⟨⟨rfl, rfl⟩, rfl⟩
  | cons b l ih =>
    obtain ⟨⟨hw, hc⟩, hb⟩ := ih (emitNegLit h vT vS acc b)
    simp only [emitNegLit, RuleEmitState.alloc, RuleEmitState.push, List.length_append,
      List.length_cons, List.length_nil] at hw hc hb
    simp only [Adds, List.foldl_cons, List.length_cons, emitNegLit, RuleEmitState.alloc,
      RuleEmitState.push]
    omega

private theorem rule_adds (off i : Nat) (r : GroundRule) (s : RuleEmitState) :
    Adds s (emitOneRule off i r s) (2 + 7 * r.pos.length + 5 * r.neg.length)
      (6 + 11 * r.pos.length + 8 * r.neg.length) := by
  simp only [emitOneRule]
  generalize hs : RuleEmitState.push _ (SlabAndRow.eqLin (SlabLin.word (off + i)) _) = s1
  have h1 : Adds s s1 2 3 := by
    subst hs
    refine ⟨rfl, ?_⟩
    simp only [RuleEmitState.alloc, RuleEmitState.push, List.length_append, List.length_cons,
      List.length_nil]
  generalize hp : List.foldl (emitPosLit _ _ _) ([], s1) r.pos = p
  have h2 := posFold_adds r.head s.alloc.1 s.alloc.2.alloc.1 r.pos ([], s1)
  rw [show List.foldl (emitPosLit r.head s.alloc.1 s.alloc.2.alloc.1) ([], s1) r.pos = p from hp] at h2
  generalize hq : List.foldl (emitNegLit _ _ _) ([], p.2) r.neg = q
  have h3 := negFold_adds r.head s.alloc.1 s.alloc.2.alloc.1 r.neg ([], p.2)
  rw [show List.foldl (emitNegLit r.head s.alloc.1 s.alloc.2.alloc.1) ([], p.2) r.neg = q from hq] at h3
  obtain ⟨⟨w1, c1⟩, ⟨⟨w2, c2⟩, b2⟩, ⟨w3, c3⟩, b3⟩ := And.intro h1 (And.intro h2 h3)
  have fold (xs : List SlabLin) (init : SlabLin) (st : RuleEmitState) := andFold_adds xs init st
  simp only [Adds] at fold
  simp only [Adds, RuleEmitState.push, List.length_append, List.length_cons, List.length_nil,
    (fold _ _ _).1, (fold _ _ _).2, List.length_map] at *
  omega

private theorem rules_add (off : Nat) (l : List GroundRule) (i : Nat) (s : RuleEmitState) :
    Adds s ((l.zipIdx i).foldl (fun s x => emitOneRule off x.2 x.1 s) s)
      (2 * l.length + 7 * (l.map fun r => r.pos.length).sum + 5 * (l.map fun r => r.neg.length).sum)
      (6 * l.length + 11 * (l.map fun r => r.pos.length).sum +
        8 * (l.map fun r => r.neg.length).sum) := by
  induction l generalizing i s with
  | nil => exact ⟨rfl, rfl⟩
  | cons r l ih =>
    obtain ⟨hw, hc⟩ := ih (i+1) (emitOneRule off i r s)
    obtain ⟨hw', hc'⟩ := rule_adds off i r s
    rw [List.zipIdx_cons, List.foldl_cons]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    exact ⟨by omega, by omega⟩

private theorem pad_adds (off m len : Nat) (s : RuleEmitState) :
    Adds s (emitArenaPadRows off m len s) 0 (len - m) := by
  unfold emitArenaPadRows
  suffices ∀ (l : List Nat) (s : RuleEmitState), Adds s (l.foldl (fun s k =>
      s.push (SlabAndRow.eqLin (SlabLin.word (off + m + k)) SlabLin.zero)) s) 0 l.length by
    simpa using this (List.range (len - m)) s
  intro l
  induction l with
  | nil => exact fun _ => ⟨rfl, rfl⟩
  | cons k l ih =>
    intro s
    obtain ⟨hw, hc⟩ := ih (s.push (SlabAndRow.eqLin (SlabLin.word (off + m + k)) SlabLin.zero))
    simp only [RuleEmitState.push, List.length_append, List.length_cons, List.length_nil] at hw hc
    simp only [Adds, List.foldl_cons, List.length_cons, RuleEmitState.push]
    omega

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a, (f a).length = c) : (l.flatMap f).length = c * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

private theorem log_least {n : Nat} (j : Nat) (hj : 1 ≤ j) (hn : n ≤ 2 ^ j) :
    natLog2CeilPos n ≤ j := by
  suffices ∀ fuel k, (∀ i, i < k → 2 ^ i < n) → natLog2CeilPos.go n fuel k (2 ^ k) ≤ j by
    simpa [natLog2CeilPos] using this 32 0 (fun _ h => absurd h (Nat.not_lt_zero _))
  have low (k : Nat) (h : ∀ i, i < k → 2 ^ i < n) : max 1 k ≤ j := by
    refine Nat.max_le.mpr ⟨hj, Nat.le_of_not_lt fun hlt => ?_⟩
    have := h j hlt
    omega
  intro fuel
  induction fuel with
  | zero => exact fun k h => low k h
  | succ fuel ih =>
    intro k h
    simp only [natLog2CeilPos.go]
    split
    · exact low k h
    · rename_i hk
      rw [show 2 * 2 ^ k = 2 ^ (k+1) by rw [Nat.pow_succ, Nat.mul_comm]]
      apply ih
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h i hi
      · omega

/-- The lookup table has the least power of two of entries that is at least
2 and at least the number of rules. -/
theorem ruleArenaLen_least (P : GroundProgram) (hm : P.rules.length < 2^32) :
    max P.rules.length 2 ≤ ruleArenaLen P ∧
    ∀ j, max P.rules.length 2 ≤ 2 ^ j → ruleArenaLen P ≤ 2 ^ j := by
  obtain ⟨one, le⟩ := natLog2CeilPos_spec (n := max 1 P.rules.length) (by omega)
  have two : 2 ^ 1 ≤ 2 ^ natLog2CeilPos (max 1 P.rules.length) :=
    Nat.pow_le_pow_right (by decide) one
  refine ⟨?_, ?_⟩
  · unfold ruleArenaLen ruleAddrBits
    omega
  · intro j hj
    have pos : 1 ≤ j := by
      cases j with
      | zero => simp at hj; omega
      | succ j => omega
    exact Nat.pow_le_pow_right (by decide) (log_least j pos (by omega))

private def afterRules (P : GroundProgram) : RuleEmitState :=
  P.rules.zipIdx.foldl (fun s x => emitOneRule (ruleArenaOff P) x.2 x.1 s)
    { nextWord := ruleArenaOff P + ruleArenaLen P }

private def afterPadding (P : GroundProgram) : RuleEmitState :=
  emitArenaPadRows (ruleArenaOff P) P.rules.length (ruleArenaLen P) (afterRules P)

private theorem afterPadding_size (P : GroundProgram) :
    (afterPadding P).nextWord = 10 * P.numAtoms + ruleArenaLen P + 2 * P.rules.length +
      7 * positiveLiterals P + 5 * negativeLiterals P ∧
    (afterPadding P).rows.length = 6 * P.rules.length + 11 * positiveLiterals P +
      8 * negativeLiterals P + (ruleArenaLen P - P.rules.length) := by
  obtain ⟨rw, rc⟩ : Adds { nextWord := ruleArenaOff P + ruleArenaLen P } (afterRules P) _ _ :=
    rules_add (ruleArenaOff P) P.rules 0 _
  obtain ⟨pw, pc⟩ : Adds (afterRules P) (afterPadding P) _ _ :=
    pad_adds (ruleArenaOff P) P.rules.length (ruleArenaLen P) (afterRules P)
  have off : ruleArenaOff P = 10 * P.numAtoms := rfl
  simp only [List.length_nil] at rw rc
  unfold positiveLiterals negativeLiterals
  exact ⟨by omega, by omega⟩

/-- Words, public words, AND constraints and lookups of the emitted system. -/
theorem emitWfsDualRankCircuit_size (P : GroundProgram) :
    let c := emitWfsDualRankCircuit P
    c.numWords = 10 * P.numAtoms + ruleArenaLen P + 2 * P.rules.length +
      7 * positiveLiterals P + 5 * negativeLiterals P ∧
    c.allAndRows.length = 9 * P.numAtoms + 6 * P.rules.length + 11 * positiveLiterals P +
      8 * negativeLiterals P + (ruleArenaLen P - P.rules.length) ∧
    c.mulRows = [] ∧ c.allShoutReads.length = 2 * P.numAtoms ∧
    c.pubIoWords.length = 2 * P.numAtoms := by
  obtain ⟨hw, hc⟩ := afterPadding_size P
  have block : (atomUniformBlock P).unrollAnd.length = 9 * P.numAtoms := by
    unfold UniformRowBlock.unrollAnd
    rw [length_flatMap_const _ _ 9 (fun _ => by rw [List.length_map]; rfl)]
    exact congrArg (9 * ·) List.length_range
  have reads : (atomUniformBlock P).unrollReads.length = 2 * P.numAtoms := by
    unfold UniformRowBlock.unrollReads
    rw [length_flatMap_const _ _ 2 (fun _ => by rw [List.length_map]; rfl)]
    exact congrArg (2 * ·) List.length_range
  have rows : (emitWfsDualRankCircuit P).allAndRows.length =
      9 * P.numAtoms + (afterPadding P).rows.length := by
    change (((atomUniformBlock P).unrollAnd ++ []) ++ (afterPadding P).rows).length = _
    rw [List.length_append, List.append_nil, block]
  have lookups : (emitWfsDualRankCircuit P).allShoutReads.length = 2 * P.numAtoms := by
    change (((atomUniformBlock P).unrollReads ++ []) ++ []).length = _
    rw [List.append_nil, List.append_nil, reads]
  refine ⟨hw, ?_, rfl, lookups, ?_⟩
  · rw [rows,hc]; omega
  · change (wfsPubIoWords P).length = _
    unfold wfsPubIoWords
    rw [length_flatMap_const _ _ 2 (fun _ => rfl),List.length_range]

/-- Words, public words, AND constraints and lookups of the emitted system. -/
theorem emitWfsSingleRankCircuit_size (P : GroundProgram) :
    let c := emitWfsSingleRankCircuit P
    c.numWords = 10 * P.numAtoms + ruleArenaLen P + 2 * P.rules.length +
      7 * positiveLiterals P + 5 * negativeLiterals P ∧
    c.allAndRows.length = 11 * P.numAtoms + 6 * P.rules.length + 11 * positiveLiterals P +
      8 * negativeLiterals P + (ruleArenaLen P - P.rules.length) ∧
    c.mulRows = [] ∧ c.allShoutReads.length = 2 * P.numAtoms ∧
    c.pubIoWords.length = 2 * P.numAtoms := by
  obtain ⟨hw, rows, _, lookups, publicSize⟩ := emitWfsDualRankCircuit_size P
  refine ⟨hw, ?_, rfl, ?_, ?_⟩
  · change ([] ++ ((emitWfsDualRankCircuit P).allAndRows.map (rewireAnd P) ++
      (List.range P.numAtoms).flatMap (boundRows P))).length = _
    rw [List.nil_append, List.length_append, List.length_map, rows,
      length_flatMap_const _ _ 2 (fun _ => rfl), List.length_range]
    omega
  · change ([] ++ (emitWfsDualRankCircuit P).allShoutReads.map (rewireRead P)).length = _
    rw [List.nil_append, List.length_map, lookups]
  · change ((emitWfsDualRankCircuit P).pubIoWords.map (redirect P)).length = _
    rw [List.length_map,publicSize]

#assert_std_axioms emitWfsDualRankCircuit_size ruleArenaLen_least emitWfsSingleRankCircuit_size

end Dsig.Logic.WfsSingleRank
