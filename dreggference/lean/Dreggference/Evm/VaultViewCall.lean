-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Lift
import Dreggference.Evm.Tactics
import Dreggference.Evm.DreggFiVault
import Dsig.Tactics.StdAxioms

/-!
# Two view calls of the emitted vault, from the first byte

`knownRoots_call` and `rootTimestamp_call` run the bytes that `EvmProg.compile` returns for
`dreggFiVaultProg` in `Jaune.Frame.run` from `pc = 0`, on the ABI calldata of the view, and
state every outcome: an exceptional halt, or a return of exactly the stored word with the
world unchanged. Gas is not bounded here, so neither theorem says that the call returns.
`fresh_of_returns` turns the two returned words into the interval test of `Lift.fuse_iff`.
For this contract it needs none of the path and entry-state premises of
`Lift.fuse_checked`.

The proof evaluates the structured program with `evalStmt` and transfers the result to the
bytes with `Tactics.hoare_to_jaune_run`, which rests on `evmCompile_sound_jaune_exit`.
-/

namespace Dreggference.Evm.ViewCall
open Jaune
set_option autoImplicit false

/-- The byte at `j` as every Jaune memory read sees it. -/
def mb (m : Memory) (j : Nat) : UInt8 := m.data.getD j 0

theorem mb_extend (m : Memory) (i n : Nat) : mb (m.extend i n) = mb m := rfl

private theorem sliceD_go (xs : Array UInt8) (acc : List UInt8) (i n : Nat) :
    Jaune.Array.sliceD.go xs acc i n 0 = (List.range n).map (fun k => xs.getD (i + k) 0) ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [Jaune.Array.sliceD.go, ih, List.range_succ, List.map_append, List.append_assoc]
    rfl

theorem read_eq (m : Memory) (i n : Nat) :
    (m.read i n).1 = (List.range n).map (fun k => mb m (i + k)) := by
  simp only [Memory.read, Jaune.Array.sliceD, sliceD_go, List.append_nil, mb]

private theorem getD_set (xs : Array UInt8) (n j : Nat) (y : UInt8) (h : n < xs.size) :
    (xs.set n y h).getD j 0 = if j = n then y else xs.getD j 0 := by
  by_cases e : j = n
  · subst e; simp [Array.getD, h]
  · simp [Array.getD, e, Ne.symm e, Array.getElem_set]

private theorem getD_writeIfInBounds (bs : List UInt8) (xs : Array UInt8) (n j : Nat) :
    (Jaune.Array.writeIfInBounds xs n bs).getD j 0 =
      if n ≤ j ∧ j < n + bs.length ∧ j < xs.size then bs.getD (j - n) 0 else xs.getD j 0 := by
  induction bs generalizing xs n with
  | nil =>
    simp only [Jaune.Array.writeIfInBounds, List.length_nil, Nat.add_zero]
    rw [ite_eq_right (by omega)]
  | cons y ys ih =>
    rw [Jaune.Array.writeIfInBounds]
    split
    · rename_i h
      rw [ih, getD_set _ _ _ _ h, Array.size_set]
      by_cases e : j = n
      · subst e; simp [h]; intro h1; omega
      · by_cases lo : n + 1 ≤ j
        · have : j - n = (j - (n+1)) + 1 := by omega
          simp only [List.length_cons, this, List.getD_cons_succ, e, ite_false]
          by_cases w : j < n + 1 + ys.length ∧ j < xs.size
          · simp [lo, w, show n ≤ j by omega, show j < n + (ys.length + 1) by omega]
          · simp only [lo, w, ite_false, true_and]
            split
            · rename_i k; exfalso; exact w ⟨by omega, k.2.2⟩
            · rfl
        · have : ¬ n ≤ j := by omega
          simp [this, lo, e]
    · rename_i h
      have : ¬ (n ≤ j ∧ j < n + (ys.length + 1) ∧ j < xs.size) := by omega
      simp [this]

private theorem getD_copy (src dst : Array UInt8) (j : Nat) (hz : ∀ k, dst.getD k 0 = 0)
    (hs : src.size ≤ dst.size) :
    (Jaune.Array.copyIfInBounds src dst).getD j 0 = src.getD j 0 := by
  have key : ∀ (l : List UInt8) (a : Array UInt8) (n : Nat),
      (List.foldl (fun (ysn : Array UInt8 × Nat) x => (ysn.fst.setIfInBounds ysn.snd x, ysn.snd + 1))
        (a, n) l).fst.getD j 0 =
        if n ≤ j ∧ j < n + l.length ∧ j < a.size then l.getD (j - n) 0 else a.getD j 0 := by
    intro l
    induction l with
    | nil =>
      intro a n
      simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
      rw [ite_eq_right (by omega)]
    | cons y ys ih =>
      intro a n
      rw [List.foldl_cons, ih]
      have hsz : (a.setIfInBounds n y).size = a.size := Array.size_setIfInBounds
      rw [hsz]
      have hset : (a.setIfInBounds n y).getD j 0 = if j = n ∧ n < a.size then y else a.getD j 0 := by
        by_cases e : j = n
        · subst e
          by_cases h : j < a.size
          · simp [Array.getD, h, Array.setIfInBounds]
          · simp [Array.getD, h, Array.setIfInBounds]
        · simp [Array.getD, e, Array.setIfInBounds]
          split
          · simp [Array.getElem_set, Ne.symm e]
          · rfl
      rw [hset]
      by_cases e : j = n
      · subst e; simp; intro h1; omega
      · by_cases lo : n + 1 ≤ j
        · have : j - n = (j - (n+1)) + 1 := by omega
          simp only [List.length_cons, this, List.getD_cons_succ, e, false_and, ite_false]
          by_cases w : j < n + 1 + ys.length ∧ j < a.size
          · simp [lo, w, show n ≤ j by omega, show j < n + (ys.length + 1) by omega]
          · simp only [lo, w, ite_false, true_and]
            split
            · rename_i k; exfalso; exact w ⟨by omega, k.2.2⟩
            · rfl
        · have : ¬ n ≤ j := by omega
          simp [this, lo, e]
  unfold Jaune.Array.copyIfInBounds
  dsimp only
  rw [← Array.foldl_toList, key]
  simp only [Nat.zero_le, true_and, Nat.zero_add, Array.length_toList, Nat.sub_zero]
  by_cases h : j < src.size
  · have h2 : j < dst.size := by omega
    simp [h, h2, Array.getD, List.getD]
  · simp only [h, false_and, ite_false, hz]
    simp [Array.getD, h]

theorem le_ceil32 (n : Nat) : n ≤ ceil32 n := by
  unfold ceil32; split <;> omega

theorem mb_write (m : Memory) (i : Nat) (bs : List UInt8) (j : Nat) :
    mb (m.write i bs) j = if i ≤ j ∧ j < i + bs.length then bs.getD (j - i) 0 else mb m j := by
  cases bs with
  | nil => simp only [Memory.write, List.length_nil, Nat.add_zero]; rw [ite_eq_right (by omega)]
  | cons b bs =>
    unfold mb
    simp only [Memory.write]
    have rep : ∀ N k, (Array.replicate N (0 : UInt8)).getD k 0 = 0 := by
      intro N k; simp [Array.getD]
    split
    · split
      · rename_i fits inside
        rw [getD_writeIfInBounds]
        by_cases w : i ≤ j ∧ j < i + (b :: bs).length
        · simp [w, show j < m.data.size by omega]
        · simp only [w, ite_false]
          split
          · rename_i k; exact absurd ⟨k.1, k.2.1⟩ w
          · rfl
      · rename_i fits outside
        rw [getD_writeIfInBounds, Array.size_copyIfInBounds, Array.size_replicate,
          getD_copy _ _ _ (rep _) (by simp only [Array.size_replicate, List.length_cons] at *; omega)]
        by_cases w : i ≤ j ∧ j < i + (b :: bs).length
        · simp [w]
        · simp only [w, ite_false]
          split
          · rename_i k; exact absurd ⟨k.1, k.2.1⟩ w
          · rfl
    · rename_i fits
      rw [getD_writeIfInBounds, Array.size_copyIfInBounds, Array.size_replicate,
        getD_copy _ _ _ (rep _) (by have := m.wf; have := le_ceil32 (i + (b :: bs).length); simp only [Array.size_replicate, List.length_cons] at *; omega)]
      by_cases w : i ≤ j ∧ j < i + (b :: bs).length
      · have := le_ceil32 (i + (b :: bs).length)
        simp only [List.length_cons] at this w
        simp [w, show j < ceil32 (i + (bs.length + 1)) by omega]
      · simp only [w, ite_false]
        split
        · rename_i k; exact absurd ⟨k.1, k.2.1⟩ w
        · rfl


/-! ## Step lemmas at hidden depth zero -/

open Dreggference.Evm.Tactics (EvmHoare)

/-- Every exceptional halt is allowed: out of gas and stack limits. -/
def HaltOk (R : Except Fault Frame.Exit → Prop) : Prop := ∀ r t, R (.ok (.halted r t))

theorem strip0 (s : Frame.State) : stripHiddenStack 0 s = s := by
  unfold stripHiddenStack; simp

theorem hoare_plain {fns : Array EvmFn} {ctx : CallContext} {rank : Nat}
    {P Q : Frame.State → Prop} {R : Except Fault Frame.Exit → Prop} (hR : HaltOk R)
    {b : UInt8} {op : PlainOp} (hdec : primOpToNextOp (.coreOp b) = some (.plain op))
    (h : ∀ s, P s → ∀ s', PlainOp.stepCore 0 ctx s op = .ok s' → Q s') :
    EvmHoare fns ctx rank 0 P Q R (.prim (.coreOp b)) := by
  intro s hs
  simp only [evalStmt, evalPrimOp, hdec, runNextOpJaune, padHiddenStack_zero, NextOp.step,
    PlainOp.step]
  cases hst : PlainOp.stepCore 0 ctx s op with
  | error e => obtain ⟨r, t⟩ := e; simp only [Step.ofHalt]; exact hR r t
  | ok s' => simp only [Step.ofHalt, strip0]; exact h s hs s' hst

theorem word_ok {ctx : CallContext} {s s' : Frame.State} {op : PlainOp} {row : WordRow}
    (hf : PlainOp.family op = .word row) (h : PlainOp.stepCore 0 ctx s op = .ok s') :
    ∃ m', row.step ctx.block.rules.opcodes ⟨0, ctx⟩ s.machine = .ok m' ∧ s' = s.withMachine m' := by
  unfold PlainOp.stepCore at h
  rw [hf] at h
  simp only [Family.step, Frame.State.liftMachine] at h
  split at h
  · cases h
  · rename_i m hm; cases h; exact ⟨m, hm, rfl⟩

theorem word_post {ctx : CallContext} {s s' : Frame.State} {op : PlainOp} {row : WordRow}
    (hf : PlainOp.family op = .word row) (h : PlainOp.stepCore 0 ctx s op = .ok s') :
    ∃ args rest, s.machine.stack = Words.toList row.arity args ++ rest ∧
      s'.machine.stack = (match row.result with
        | none => rest
        | some f => f args ⟨⟨0, ctx⟩, s.machine.memory.size, s.machine.returnData,
            s'.machine.gasLeft⟩ :: rest) ∧
      s'.machine.memory = s.machine.memory ∧ s'.world = s.world := by
  obtain ⟨m', hm, rfl⟩ := word_ok hf h
  obtain ⟨_, args, rest, hst, _, hout, hmem, _⟩ := WordRow.step_ok hm
  exact ⟨args, rest, hst, hout, hmem, rfl⟩

/-- Keep the world and every memory byte. -/
def Keep (s t : Frame.State) : Prop := t.world = s.world ∧ mb t.machine.memory = mb s.machine.memory

theorem binary_post {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256 → U256} {cost : Nat}
    (hf : PlainOp.family op = .word (WordRow.binary f cost))
    (h : PlainOp.stepCore 0 ctx s op = .ok s') {a b : U256} {rest : List U256}
    (hs : s.machine.stack = a :: b :: rest) :
    s'.machine.stack = f a b :: rest ∧ Keep s s' := by
  obtain ⟨⟨x, y⟩, rest', hst, hout, hmem, hw⟩ := word_post hf h
  simp only [WordRow.binary, Words.toList] at hst hout
  rw [hs] at hst
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst
  obtain ⟨rfl, rfl, rfl⟩ := hst
  exact ⟨hout, hw, by rw [hmem]⟩

theorem unary_post {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256} {cost : Nat}
    (hf : PlainOp.family op = .word (WordRow.unary f cost))
    (h : PlainOp.stepCore 0 ctx s op = .ok s') {a : U256} {rest : List U256}
    (hs : s.machine.stack = a :: rest) :
    s'.machine.stack = f a :: rest ∧ Keep s s' := by
  obtain ⟨x, rest', hst, hout, hmem, hw⟩ := word_post hf h
  simp only [WordRow.unary, Words.toList] at hst hout
  rw [hs] at hst
  have e : a :: rest = (x : U256) :: rest' := hst
  injection e with e1 e2
  subst e1; subst e2
  exact ⟨hout, hw, by rw [hmem]⟩

theorem context_post {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {read : Word.View → U256} {cost : Nat}
    (hf : PlainOp.family op = .word (WordRow.context cost read))
    (h : PlainOp.stepCore 0 ctx s op = .ok s') {v : U256}
    (hv : ∀ view : Word.View, view.toEnv.context = ctx → read view = v) :
    s'.machine.stack = v :: s.machine.stack ∧ Keep s s' := by
  obtain ⟨x, rest', hst, hout, hmem, hw⟩ := word_post hf h
  simp only [WordRow.context, Words.toList, List.nil_append] at hst hout
  rw [hv _ rfl, ← hst] at hout
  exact ⟨hout, hw, by rw [hmem]⟩


theorem mem_ok {ctx : CallContext} {s s' : Frame.State} {op : PlainOp} {row : MemoryRow}
    (hf : PlainOp.family op = .memory row) (h : PlainOp.stepCore 0 ctx s op = .ok s') :
    ∃ m', row.step ctx.block.rules.opcodes ctx s.machine = .ok m' ∧ s' = s.withMachine m' := by
  unfold PlainOp.stepCore at h
  rw [hf] at h
  simp only [Family.step, Frame.State.liftMachine] at h
  split at h
  · cases h
  · rename_i m hm; cases h; exact ⟨m, hm, rfl⟩

theorem mload_post {ctx : CallContext} {s s' : Frame.State}
    (h : PlainOp.stepCore 0 ctx s .mload = .ok s') {i : U256} {rest : List U256}
    (hs : s.machine.stack = i :: rest) :
    s'.machine.stack = Bytes.toU256 (s.machine.memory.read i.toNat 32).1 :: rest ∧ Keep s s' := by
  obtain ⟨m', hm, rfl⟩ := mem_ok rfl h
  obtain ⟨_, x, rest', pushed, hst, _, happ, hout, _, _⟩ := MemoryRow.step_ok hm
  have e : i :: rest = (x : U256) :: rest' := hs.symm.trans hst
  injection e with e1 e2
  subst e1; subst e2
  simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
  obtain ⟨hmem, hp⟩ := happ
  subst hp
  refine ⟨hout, rfl, ?_⟩
  show mb m'.memory = mb s.machine.memory
  rw [← hmem]; rfl

theorem mstore_post {ctx : CallContext} {s s' : Frame.State}
    (h : PlainOp.stepCore 0 ctx s .mstore = .ok s') {i x : U256} {rest : List U256}
    (hs : s.machine.stack = i :: x :: rest) :
    s'.machine.stack = rest ∧ s'.world = s.world ∧
      s'.machine.memory = s.machine.memory.write i.toNat x.toBytes := by
  obtain ⟨m', hm, rfl⟩ := mem_ok rfl h
  obtain ⟨_, ⟨a, b⟩, rest', pushed, hst, _, happ, hout, _, _⟩ := MemoryRow.step_ok hm
  have e : i :: x :: rest = (a : U256) :: (b : U256) :: rest' := hs.symm.trans hst
  injection e with e1 e2
  injection e2 with e2 e3
  subst e1; subst e2; subst e3
  simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
  obtain ⟨hmem, hp⟩ := happ
  subst hp
  exact ⟨hout, rfl, hmem.symm⟩

theorem keccak_post {ctx : CallContext} {s s' : Frame.State}
    (h : PlainOp.stepCore 0 ctx s .keccak256 = .ok s') {i n : U256} {rest : List U256}
    (hs : s.machine.stack = i :: n :: rest) :
    s'.machine.stack = (s.machine.memory.read i.toNat n.toNat).1.keccak :: rest ∧ Keep s s' := by
  obtain ⟨m', hm, rfl⟩ := mem_ok rfl h
  obtain ⟨_, ⟨a, b⟩, rest', pushed, hst, _, happ, hout, _, _⟩ := MemoryRow.step_ok hm
  have e : i :: n :: rest = (a : U256) :: (b : U256) :: rest' := hs.symm.trans hst
  injection e with e1 e2
  injection e2 with e2 e3
  subst e1; subst e2; subst e3
  rw [MemoryEffect.apply_digest] at happ
  simp only [Option.some.injEq, Prod.mk.injEq] at happ
  obtain ⟨hmem, hp⟩ := happ
  subst hp
  refine ⟨hout, rfl, ?_⟩
  show mb m'.memory = mb s.machine.memory
  rw [← hmem]; rfl

theorem sload_post {ctx : CallContext} {s s' : Frame.State}
    (h : PlainOp.stepCore 0 ctx s .sload = .ok s') {k : U256} {rest : List U256}
    (hs : s.machine.stack = k :: rest) :
    s'.machine.stack = (Jaune.State.get s.world.state ctx.recipient).storage.get k :: rest ∧
      Keep s s' := by
  unfold PlainOp.stepCore at h
  simp only [PlainOp.family, Family.step, Frame.State.liftRead] at h
  split at h
  · cases h
  · rename_i m t hm
    cases h
    obtain ⟨_, key, m₁, hp, _, _, _, hdone⟩ := ReadRow.step_ok hm
    simp only [ReadTarget.pop] at hp
    obtain ⟨rest', hst, rfl⟩ := MemoryReadFacts.pop_ok_inversion hp
    rw [hs] at hst
    injection hst with e1 e2
    subst e1; subst e2
    obtain ⟨_, _, rfl⟩ := hdone
    refine ⟨?_, ?_, ?_⟩
    · rw [(Frame.State.applyReadTouch_keeps _ _ _).1]; rfl
    · exact (Frame.State.applyReadTouch_keeps _ _ _).2.1
    · show mb _ = _
      rw [(Frame.State.applyReadTouch_keeps _ _ _).1]; rfl

theorem hoare_push {fns : Array EvmFn} {ctx : CallContext} {rank : Nat}
    {P Q : Frame.State → Prop} {R : Except Fault Frame.Exit → Prop} (hR : HaltOk R)
    {bs : List UInt8} (h1 : 1 ≤ bs.length) (h32 : bs.length ≤ 32)
    (h : ∀ s, P s → ∀ s', s'.machine.stack = Bytes.toU256 bs :: s.machine.stack → Keep s s' → Q s') :
    EvmHoare fns ctx rank 0 P Q R (.prim (.pushBytes bs)) := by
  intro s hs
  have hdec : primOpToNextOp (.pushBytes bs) = some (.push bs h32) := by
    simp [primOpToNextOp, h1, h32]
  simp only [evalStmt, evalPrimOp, hdec, runNextOpJaune, padHiddenStack_zero, NextOp.step,
    Family.step, Frame.State.liftMachine]
  cases hm : (NextOp.pushRow bs).step ctx.block.rules.opcodes ⟨0, ctx⟩ s.machine with
  | error e => obtain ⟨r, m⟩ := e; simp only [Step.ofHalt]; exact hR _ _
  | ok m =>
    simp only [Step.ofHalt, strip0]
    obtain ⟨_, args, rest, hst, _, hout, hmem, _⟩ := WordRow.step_ok hm
    simp only [NextOp.pushRow, Words.toList, List.nil_append] at hst hout
    refine h s hs _ ?_ ⟨rfl, ?_⟩
    · show m.stack = _
      rw [hout, hst]
    · show mb m.memory = mb s.machine.memory
      rw [hmem]

theorem hoare_push0 {fns : Array EvmFn} {ctx : CallContext} {rank : Nat}
    {P Q : Frame.State → Prop} {R : Except Fault Frame.Exit → Prop} (hR : HaltOk R)
    (h : ∀ s, P s → ∀ s', s'.machine.stack = 0 :: s.machine.stack → Keep s s' → Q s') :
    EvmHoare fns ctx rank 0 P Q R (.prim (.coreOp 0x5f)) := by
  intro s hs
  have hdec : primOpToNextOp (.coreOp 0x5f) = some (.push [] (by decide)) := rfl
  simp only [evalStmt, evalPrimOp, hdec, runNextOpJaune, padHiddenStack_zero, NextOp.step,
    Family.step, Frame.State.liftMachine]
  cases hm : (NextOp.pushRow []).step ctx.block.rules.opcodes ⟨0, ctx⟩ s.machine with
  | error e => obtain ⟨r, m⟩ := e; simp only [Step.ofHalt]; exact hR _ _
  | ok m =>
    simp only [Step.ofHalt, strip0]
    obtain ⟨_, args, rest, hst, _, hout, hmem, _⟩ := WordRow.step_ok hm
    simp only [NextOp.pushRow, Words.toList, List.nil_append] at hst hout
    refine h s hs _ ?_ ⟨rfl, ?_⟩
    · show m.stack = _
      rw [hout, hst]; rfl
    · show mb m.memory = mb s.machine.memory
      rw [hmem]


/-! ## Glue steps of `ifNz` -/

theorem Keep.trans {s t u : Frame.State} (h1 : Keep s t) (h2 : Keep t u) : Keep s u :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem lift_ok {core : Machine → Except (ExceptionalHalt × Machine) Machine}
    {s s' : Frame.State} (h : s.liftMachine core = .ok s') :
    ∃ m, core s.machine = .ok m ∧ s' = s.withMachine m := by
  unfold Frame.State.liftMachine at h
  split at h
  · cases h
  · rename_i m hm; cases h; exact ⟨m, hm, rfl⟩

private theorem charge_ok {s s' : Frame.State} {c : Nat} (h : s.chargeGas c = .ok s') :
    s'.machine.stack = s.machine.stack ∧ Keep s s' := by
  obtain ⟨m, hm, rfl⟩ := lift_ok h
  obtain ⟨_, rfl⟩ := MemoryReadFacts.chargeGas_ok_inversion hm
  exact ⟨rfl, rfl, rfl⟩

theorem glue_iszero_ok {ctx : CallContext} {s s' : Frame.State}
    (h : stepGlueIszero ctx s = .ok s') {a : U256} {rest : List U256}
    (hs : s.machine.stack = a :: rest) :
    s'.machine.stack = a.eqCheck 0 :: rest ∧ Keep s s' := by
  unfold stepGlueIszero at h
  split at h
  · cases h
  · rename_i t ht; cases h
    exact unary_post (f := fun x => x.eqCheck 0) (cost := Gas.veryLow) rfl ht hs

theorem glue_push2_ok {s s' : Frame.State} {w : U256} (h : stepGluePush2 s w = .ok s') :
    s'.machine.stack = w :: s.machine.stack ∧ Keep s s' := by
  unfold stepGluePush2 at h
  split at h
  · cases h
  · rename_i s1 h1
    split at h
    · cases h
    · rename_i s2 h2
      cases h
      obtain ⟨e1, k1⟩ := charge_ok h1
      obtain ⟨m, hm, rfl⟩ := lift_ok h2
      obtain ⟨_, rfl⟩ := MemoryReadFacts.push_ok_inversion hm
      exact ⟨by simp [Frame.State.withMachine, e1], k1.trans ⟨rfl, rfl⟩⟩

private theorem pop_ok {s s' : Frame.State} {x : U256} (h : s.pop = .ok (x, s')) :
    ∃ rest, s.machine.stack = x :: rest ∧ s'.machine.stack = rest ∧ Keep s s' := by
  unfold Frame.State.pop Frame.State.liftMachineValue at h
  split at h
  · cases h
  · rename_i a m hm
    cases h
    obtain ⟨rest, hs, rfl⟩ := MemoryReadFacts.pop_ok_inversion hm
    exact ⟨rest, hs, rfl, rfl, rfl⟩

theorem glue_jumpi_ok {s s' : Frame.State} {c : U256} (h : stepGlueJumpi s = .ok (c, s')) :
    ∃ d rest, s.machine.stack = d :: c :: rest ∧ s'.machine.stack = rest ∧ Keep s s' := by
  unfold stepGlueJumpi at h
  split at h
  · cases h
  · rename_i d s1 h1
    split at h
    · cases h
    · rename_i c' s2 h2
      split at h
      · cases h
      · rename_i s3 h3
        cases h
        obtain ⟨r1, e1, f1, k1⟩ := pop_ok h1
        obtain ⟨r2, e2, f2, k2⟩ := pop_ok h2
        obtain ⟨e3, k3⟩ := charge_ok h3
        refine ⟨d, r2, ?_, by rw [e3, f2], k1.trans (k2.trans k3)⟩
        rw [e1, ← f1, e2]

theorem glue_jump_ok {s s' : Frame.State} (h : stepGlueJump s = .ok s') :
    ∃ d, s.machine.stack = d :: s'.machine.stack ∧ Keep s s' := by
  unfold stepGlueJump at h
  split at h
  · cases h
  · rename_i d s1 h1
    split at h
    · cases h
    · rename_i s2 h2
      cases h
      obtain ⟨r1, e1, f1, k1⟩ := pop_ok h1
      obtain ⟨e2, k2⟩ := charge_ok h2
      exact ⟨d, by rw [e1, e2, f1], k1.trans k2⟩

theorem glue_jumpdest_ok {s s' : Frame.State} (h : stepGlueJumpdest s = .ok s') :
    s'.machine.stack = s.machine.stack ∧ Keep s s' := by
  unfold stepGlueJumpdest at h
  split at h
  · cases h
  · rename_i t ht; cases h; exact charge_ok ht

theorem glue_iszero_err {ctx : CallContext} {s : Frame.State} {e : Frame.Exit}
    (h : stepGlueIszero ctx s = .error e) : ∃ r t, e = .halted r t := by
  unfold stepGlueIszero at h; split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

theorem glue_push2_err {s : Frame.State} {w : U256} {e : Frame.Exit}
    (h : stepGluePush2 s w = .error e) : ∃ r t, e = .halted r t := by
  unfold stepGluePush2 at h; split at h
  · cases h; exact ⟨_, _, rfl⟩
  · split at h
    · cases h; exact ⟨_, _, rfl⟩
    · cases h

theorem glue_jumpi_err {s : Frame.State} {e : Frame.Exit}
    (h : stepGlueJumpi s = .error e) : ∃ r t, e = .halted r t := by
  unfold stepGlueJumpi at h; split at h
  · cases h; exact ⟨_, _, rfl⟩
  · split at h
    · cases h; exact ⟨_, _, rfl⟩
    · split at h
      · cases h; exact ⟨_, _, rfl⟩
      · cases h

theorem glue_jump_err {s : Frame.State} {e : Frame.Exit}
    (h : stepGlueJump s = .error e) : ∃ r t, e = .halted r t := by
  unfold stepGlueJump at h; split at h
  · cases h; exact ⟨_, _, rfl⟩
  · split at h
    · cases h; exact ⟨_, _, rfl⟩
    · cases h

theorem glue_jumpdest_err {s : Frame.State} {e : Frame.Exit}
    (h : stepGlueJumpdest s = .error e) : ∃ r t, e = .halted r t := by
  unfold stepGlueJumpdest at h; split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h


/-! ## Branches -/

/-- A zero on top of the stack takes the else branch. -/
theorem hoare_ifNz_zero {fns : Array EvmFn} {ctx : CallContext} {rank : Nat}
    {P Pe Qe Q : Frame.State → Prop} {R : Except Fault Frame.Exit → Prop} (hR : HaltOk R)
    {thenS elseS : EvmStmt}
    (hP : ∀ s, P s → ∃ rest, s.machine.stack = 0 :: rest ∧
      ∀ t, Keep s t → t.machine.stack = rest → Pe t)
    (he : EvmHoare fns ctx rank 0 Pe Qe R elseS)
    (hQ : ∀ t u, Qe t → Keep t u → u.machine.stack = t.machine.stack → Q u) :
    EvmHoare fns ctx rank 0 P Q R (.ifNz thenS elseS) := by
  intro s hs
  obtain ⟨rest, hst, hPe⟩ := hP s hs
  simp only [evalStmt, padHiddenStack_zero, strip0]
  cases h1 : stepGlueIszero ctx s with
  | error e => obtain ⟨r, t, rfl⟩ := glue_iszero_err h1; exact hR r t
  | ok s1 =>
    obtain ⟨e1, k1⟩ := glue_iszero_ok h1 hst
    simp only
    cases h2 : stepGluePush2 s1 0 with
    | error e => obtain ⟨r, t, rfl⟩ := glue_push2_err h2; exact hR r t
    | ok s2 =>
      obtain ⟨e2, k2⟩ := glue_push2_ok h2
      simp only
      cases h3 : stepGlueJumpi s2 with
      | error e => obtain ⟨r, t, rfl⟩ := glue_jumpi_err h3; exact hR r t
      | ok p =>
        obtain ⟨c, s3⟩ := p
        obtain ⟨d, r3, e3, f3, k3⟩ := glue_jumpi_ok h3
        rw [e2, e1] at e3
        injection e3 with _ e3
        injection e3 with ec e3
        have hc : c ≠ 0 := by rw [← ec]; decide
        simp only [hc, ↓reduceIte]
        cases h4 : stepGlueJumpdest s3 with
        | error e => obtain ⟨r, t, rfl⟩ := glue_jumpdest_err h4; exact hR r t
        | ok s4 =>
          obtain ⟨e4, k4⟩ := glue_jumpdest_ok h4
          simp only
          have pe : Pe s4 := hPe s4 (k1.trans (k2.trans (k3.trans k4))) (by rw [e4, f3, ← e3])
          have spec := he s4 pe
          cases hev : evalStmt fns ctx rank elseS 0 s4 with
          | halt out => rw [hev] at spec; exact spec
          | cont s5 =>
            rw [hev] at spec
            simp only
            cases h6 : stepGlueJumpdest s5 with
            | error e => obtain ⟨r, t, rfl⟩ := glue_jumpdest_err h6; exact hR r t
            | ok s6 =>
              obtain ⟨e6, k6⟩ := glue_jumpdest_ok h6
              exact hQ s5 s6 spec k6 e6

/-- A nonzero word on top of the stack takes the then branch. -/
theorem hoare_ifNz_nonzero {fns : Array EvmFn} {ctx : CallContext} {rank : Nat}
    {P Pt Qt Q : Frame.State → Prop} {R : Except Fault Frame.Exit → Prop} (hR : HaltOk R)
    {thenS elseS : EvmStmt}
    (hP : ∀ s, P s → ∃ c rest, c ≠ 0 ∧ s.machine.stack = c :: rest ∧
      ∀ t, Keep s t → t.machine.stack = rest → Pt t)
    (ht : EvmHoare fns ctx rank 0 Pt Qt R thenS)
    (hQ : ∀ t u, Qt t → Keep t u → u.machine.stack = t.machine.stack → Q u) :
    EvmHoare fns ctx rank 0 P Q R (.ifNz thenS elseS) := by
  intro s hs
  obtain ⟨c0, rest, hc0, hst, hPt⟩ := hP s hs
  simp only [evalStmt, padHiddenStack_zero, strip0]
  cases h1 : stepGlueIszero ctx s with
  | error e => obtain ⟨r, t, rfl⟩ := glue_iszero_err h1; exact hR r t
  | ok s1 =>
    obtain ⟨e1, k1⟩ := glue_iszero_ok h1 hst
    simp only
    cases h2 : stepGluePush2 s1 0 with
    | error e => obtain ⟨r, t, rfl⟩ := glue_push2_err h2; exact hR r t
    | ok s2 =>
      obtain ⟨e2, k2⟩ := glue_push2_ok h2
      simp only
      cases h3 : stepGlueJumpi s2 with
      | error e => obtain ⟨r, t, rfl⟩ := glue_jumpi_err h3; exact hR r t
      | ok p =>
        obtain ⟨c, s3⟩ := p
        obtain ⟨d, r3, e3, f3, k3⟩ := glue_jumpi_ok h3
        rw [e2, e1] at e3
        injection e3 with _ e3
        injection e3 with ec e3
        have hc : c = 0 := by rw [← ec]; simp [U256.eqCheck, hc0]
        simp only [hc, ↓reduceIte]
        have pt : Pt s3 := hPt s3 (k1.trans (k2.trans k3)) (by rw [f3, ← e3])
        have spec := ht s3 pt
        cases hev : evalStmt fns ctx rank thenS 0 s3 with
        | halt out => rw [hev] at spec; exact spec
        | cont s4 =>
          rw [hev] at spec
          simp only
          cases h5 : stepGluePush2 s4 0 with
          | error e => obtain ⟨r, t, rfl⟩ := glue_push2_err h5; exact hR r t
          | ok s5 =>
            obtain ⟨e5, k5⟩ := glue_push2_ok h5
            simp only
            cases h6 : stepGlueJump s5 with
            | error e => obtain ⟨r, t, rfl⟩ := glue_jump_err h6; exact hR r t
            | ok s6 =>
              obtain ⟨d6, e6, k6⟩ := glue_jump_ok h6
              simp only
              cases h7 : stepGlueJumpdest s6 with
              | error e => obtain ⟨r, t, rfl⟩ := glue_jumpdest_err h7; exact hR r t
              | ok s7 =>
                obtain ⟨e7, k7⟩ := glue_jumpdest_ok h7
                refine hQ s4 s7 spec (k5.trans (k6.trans k7)) ?_
                rw [e7]
                rw [e5] at e6
                injection e6 with _ e6
                exact e6.symm


/-! ## Explicit memory and stack -/

def upd (F : Nat → UInt8) (i : Nat) (bs : List UInt8) : Nat → UInt8 :=
  fun j => if i ≤ j ∧ j < i + bs.length then bs.getD (j - i) 0 else F j

def rd (F : Nat → UInt8) (i n : Nat) : List UInt8 := (List.range n).map (fun k => F (i + k))

theorem mb_write' (m : Memory) (i : Nat) (bs : List UInt8) :
    mb (m.write i bs) = upd (mb m) i bs := funext (mb_write m i bs)

theorem read_rd (m : Memory) (i n : Nat) : (m.read i n).1 = rd (mb m) i n := read_eq m i n

theorem rd_upd_same (F : Nat → UInt8) (i : Nat) (bs : List UInt8) :
    rd (upd F i bs) i bs.length = bs := by
  apply List.ext_getElem
  · simp [rd]
  · intro k h1 h2
    simp only [rd, upd, List.getElem_map, List.getElem_range] at h1 ⊢
    simp only [List.length_map, List.length_range] at h1
    rw [ite_eq_left ⟨by omega, by omega⟩]
    simp [show i + k - i = k by omega, List.getD, h2]

theorem rd_upd_pair (F : Nat → UInt8) (i : Nat) (x y : List UInt8) (hx : x.length = 32)
    (hy : y.length = 32) :
    rd (upd (upd F i x) (i + 32) y) i 64 = x ++ y := by
  apply List.ext_getElem
  · simp [rd, hx, hy]
  · intro k h1 h2
    rw [List.length_append, hx, hy] at h2
    simp only [rd, upd, List.getElem_map, List.getElem_range]
    simp only [rd, List.length_map, List.length_range] at h1
    by_cases lo : k < 32
    · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, List.getElem_append_left (by omega)]
      simp [show i + k - i = k by omega, List.getD, hx, lo]
    · rw [ite_eq_left ⟨by omega, by omega⟩, List.getElem_append_right (by omega)]
      simp [show i + k - (i + 32) = k - 32 by omega, List.getD, hx]
      rw [List.getElem?_eq_getElem (by omega)]; rfl

/-- World, every memory byte and the stack, exactly. -/
def St (w0 : World) (F : Nat → UInt8) (stk : List U256) (s : Frame.State) : Prop :=
  s.world = w0 ∧ mb s.machine.memory = F ∧ s.machine.stack = stk

theorem St.keep {w0 : World} {F : Nat → UInt8} {stk stk' : List U256} {s t : Frame.State}
    (h : St w0 F stk s) (k : Keep s t) (e : t.machine.stack = stk') : St w0 F stk' t :=
  ⟨k.1.trans h.1, k.2.trans h.2.1, e⟩

variable {fns : Array EvmFn} {ctx : CallContext} {rank : Nat} {R : Except Fault Frame.Exit → Prop}
  {w0 : World} {F : Nat → UInt8}

/-- The value `pushWord w` places on the stack. -/
def pushVal : EvmStmt → U256
  | .prim (.pushBytes bs) => Bytes.toU256 bs
  | _ => 0

private theorem natToBytesBE_go_length (k v : Nat) (acc : List UInt8) :
    (natToBytesBE.go k v acc).length = k + acc.length := by
  induction k generalizing v acc with
  | zero => simp [natToBytesBE.go]
  | succ k ih => rw [natToBytesBE.go, ih]; simp; omega

private theorem byteWidth_pos (f n : Nat) : 1 ≤ EvmDsl.pushWord.byteWidth f n := by
  cases f with
  | zero => simp [EvmDsl.pushWord.byteWidth]
  | succ f => simp only [EvmDsl.pushWord.byteWidth]; split <;> omega

theorem st_pushWord (hR : HaltOk R) (w : Word) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F stk) (St w0 F (pushVal (EvmDsl.pushWord w) :: stk)) R
      (EvmDsl.pushWord w) := by
  unfold EvmDsl.pushWord
  split
  · exact hoare_push0 hR (fun s hs s' e k => hs.keep k (by rw [e, hs.2.2]; rfl))
  · have hl : (natToBytesBE (Nat.min 32 (EvmDsl.pushWord.byteWidth 32 w.toNat)) w.toNat).length =
        Nat.min 32 (EvmDsl.pushWord.byteWidth 32 w.toNat) := by
      simp [natToBytesBE, natToBytesBE_go_length]
    have hb := byteWidth_pos 32 w.toNat
    refine hoare_push hR (by rw [hl]; simp [Nat.min_def]; split <;> omega)
      (by rw [hl]; exact Nat.min_le_left _ _) (fun s hs s' e k => hs.keep k ?_)
    rw [e, hs.2.2]; rfl

theorem st_pushNat (hR : HaltOk R) (c : Nat) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F stk) (St w0 F (pushVal (EvmDsl.pushNat c) :: stk)) R
      (EvmDsl.pushNat c) := st_pushWord hR _ stk

theorem st_binary (hR : HaltOk R) {b : UInt8} {op : PlainOp} {f : U256 → U256 → U256} {cost : Nat}
    (hdec : primOpToNextOp (.coreOp b) = some (.plain op))
    (hf : PlainOp.family op = .word (WordRow.binary f cost)) (x y : U256) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F (x :: y :: stk)) (St w0 F (f x y :: stk)) R
      (.prim (.coreOp b)) :=
  hoare_plain hR hdec fun _ hs _ h =>
    let ⟨e, k⟩ := binary_post hf h hs.2.2
    hs.keep k e

theorem st_unary (hR : HaltOk R) {b : UInt8} {op : PlainOp} {f : U256 → U256} {cost : Nat}
    (hdec : primOpToNextOp (.coreOp b) = some (.plain op))
    (hf : PlainOp.family op = .word (WordRow.unary f cost)) (x : U256) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F (x :: stk)) (St w0 F (f x :: stk)) R (.prim (.coreOp b)) :=
  hoare_plain hR hdec fun _ hs _ h =>
    let ⟨e, k⟩ := unary_post hf h hs.2.2
    hs.keep k e

theorem st_context (hR : HaltOk R) {b : UInt8} {op : PlainOp} {read : Word.View → U256}
    {cost : Nat} (hdec : primOpToNextOp (.coreOp b) = some (.plain op))
    (hf : PlainOp.family op = .word (WordRow.context cost read)) {v : U256}
    (hv : ∀ view : Word.View, view.toEnv.context = ctx → read view = v) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F stk) (St w0 F (v :: stk)) R (.prim (.coreOp b)) :=
  hoare_plain hR hdec fun s hs s' h =>
    let ⟨e, k⟩ := context_post hf h hv
    hs.keep k (by rw [e, hs.2.2])

theorem st_calldataload (hR : HaltOk R) (x : U256) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F (x :: stk))
      (St w0 F (Bytes.toU256 (ctx.calldata.sliceD x.toNat 32 0) :: stk)) R (.prim (.coreOp 0x35)) :=
  hoare_plain hR (op := .calldataload) (by decide) fun s hs s' h => by
    obtain ⟨a, rest', hst, hout, hmem, hw⟩ := word_post rfl h
    simp only [Words.toList] at hst hout
    rw [hs.2.2] at hst
    have e : x :: stk = (a : U256) :: rest' := hst
    injection e with e1 e2
    subst e1; subst e2
    exact hs.keep ⟨hw, by rw [hmem]⟩ hout

theorem st_mload (hR : HaltOk R) (i : U256) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F (i :: stk))
      (St w0 F (Bytes.toU256 (rd F i.toNat 32) :: stk)) R (.prim (.coreOp 0x51)) :=
  hoare_plain hR (op := .mload) (by decide) fun s hs s' h => by
    obtain ⟨e, k⟩ := mload_post h hs.2.2
    refine hs.keep k ?_
    rw [e, read_rd, hs.2.1]

theorem st_mstore (hR : HaltOk R) (i x : U256) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F (i :: x :: stk))
      (St w0 (upd F i.toNat x.toBytes) stk) R (.prim (.coreOp 0x52)) :=
  hoare_plain hR (op := .mstore) (by decide) fun s hs s' h => by
    obtain ⟨e, hw, hm⟩ := mstore_post h hs.2.2
    exact ⟨hw.trans hs.1, by rw [hm, mb_write', hs.2.1], e⟩

theorem st_keccak (hR : HaltOk R) (i n : U256) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F (i :: n :: stk))
      (St w0 F (Bytes.keccak (rd F i.toNat n.toNat) :: stk)) R (.prim (.coreOp 0x20)) :=
  hoare_plain hR (op := .keccak256) (by decide) fun s hs s' h => by
    obtain ⟨e, k⟩ := keccak_post h hs.2.2
    refine hs.keep k ?_
    rw [e, read_rd, hs.2.1]

theorem st_sload (hR : HaltOk R) (k : U256) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F (k :: stk))
      (St w0 F ((Jaune.State.get w0.state ctx.recipient).storage.get k :: stk)) R
      (.prim (.coreOp 0x54)) :=
  hoare_plain hR (op := .sload) (by decide) fun s hs s' h => by
    obtain ⟨e, kp⟩ := sload_post h hs.2.2
    refine hs.keep kp ?_
    rw [e, hs.1]


/-! ## Selector dispatch -/

open Dreggference.Evm.Tactics (hoare_seq)
open EvmDsl

/-- The selector constant a route compares against. -/
def selVal (sig : String) : U256 := pushVal (pushU32 (abiSelector32 sig))

theorem pushVal_zero : pushVal (pushNat 0) = 0 := rfl

theorem st_getVar0 (hR : HaltOk R) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F stk) (St w0 F (Bytes.toU256 (rd F 0 32) :: stk)) R
      (getVar 0) :=
  hoare_seq (st_pushNat hR 0 stk) (by
    have h := st_mload (fns := fns) (ctx := ctx) (rank := rank) (w0 := w0) (F := F) hR
      (pushVal (pushNat 0)) stk
    rwa [pushVal_zero] at h)

/-- Stack effect of comparing the stored selector with a route's constant. -/
theorem st_cmp (hR : HaltOk R) (sig : String) :
    EvmHoare fns ctx rank 0 (St w0 F [])
      (St w0 F [U256.eqCheck (Bytes.toU256 (rd F 0 32)) (selVal sig)]) R
      (eEq (getVar 0) (pushU32 (abiSelector32 sig))) :=
  hoare_seq (st_pushNat hR _ []) (hoare_seq (st_getVar0 hR _)
    (st_binary hR (op := .eq) (by decide) rfl _ _ []))

theorem cmp_skip (hR : HaltOk R) {v : U256} (hrd : rd F 0 32 = v.toBytes) {sig : String}
    (hv : selVal sig ≠ v) {h rest : EvmStmt}
    (hrest : EvmHoare fns ctx rank 0 (St w0 F []) (fun _ => False) R rest) :
    EvmHoare fns ctx rank 0 (St w0 F []) (fun _ => False) R
      (ifThenElse (eEq (getVar 0) (pushU32 (abiSelector32 sig))) h rest) := by
  refine hoare_seq (st_cmp hR sig) (hoare_ifNz_zero hR ?_ hrest (fun _ _ f => f.elim))
  intro s hs
  refine ⟨[], ?_, fun t k e => hs.keep k e⟩
  rw [hs.2.2, hrd, U256.toU256_toBytes]
  simp [U256.eqCheck, Ne.symm hv]

theorem cmp_take (hR : HaltOk R) {v : U256} (hrd : rd F 0 32 = v.toBytes) {sig : String}
    (hv : selVal sig = v) {h rest : EvmStmt}
    (hh : EvmHoare fns ctx rank 0 (St w0 F []) (fun _ => False) R h) :
    EvmHoare fns ctx rank 0 (St w0 F []) (fun _ => False) R
      (ifThenElse (eEq (getVar 0) (pushU32 (abiSelector32 sig))) h rest) := by
  refine hoare_seq (st_cmp hR sig) (hoare_ifNz_nonzero hR ?_ hh (fun _ _ f => f.elim))
  intro s hs
  refine ⟨1, [], by decide, ?_, fun t k e => hs.keep k e⟩
  rw [hs.2.2, hrd, U256.toU256_toBytes, hv]
  simp [U256.eqCheck]

/-- The handler of the first route whose selector constant is `v`. -/
def firstMatch (v : U256) : List (String × EvmStmt) → Option EvmStmt
  | [] => none
  | (sig, h) :: rest => if selVal sig = v then some h else firstMatch v rest

theorem dispatch_body (hR : HaltOk R) {v : U256} (hrd : rd F 0 32 = v.toBytes)
    (fb : EvmStmt) {body : EvmStmt}
    (hb : EvmHoare fns ctx rank 0 (St w0 F []) (fun _ => False) R body) :
    ∀ routes, firstMatch v routes = some body →
      EvmHoare fns ctx rank 0 (St w0 F []) (fun _ => False) R
        (routes.foldr (fun (sig, handler) rest =>
          ifThenElse (eEq (getVar 0) (pushU32 (abiSelector32 sig))) handler rest) fb)
  | [], h => by cases h
  | (sig, handler) :: rest, h => by
    simp only [firstMatch] at h
    simp only [List.foldr_cons]
    split at h
    · rename_i e
      cases h
      exact cmp_take hR hrd e hb
    · rename_i e
      exact cmp_skip hR hrd e (dispatch_body hR hrd fb hb rest h)


/-! ## The route body -/

/-- Partial correctness of a view call: an exceptional halt, or a successful
    return of exactly `out` with the world unchanged. -/
def ViewExit (out : Bytes) (w0 : World) : Except Fault Frame.Exit → Prop
  | .ok (.finished o t) => o = out ∧ t.world = w0
  | .ok (.halted _ _) => True
  | _ => False

theorem viewExit_haltOk (out : Bytes) (w0 : World) : HaltOk (ViewExit out w0) :=
  fun _ _ => trivial

theorem st_return {Q : Frame.State → Prop} {out : Bytes} (a b : U256) (stk : List U256)
    (h : rd F a.toNat b.toNat = out) :
    EvmHoare fns ctx rank 0 (St w0 F (a :: b :: stk)) Q (ViewExit out w0) (.halt .returnOp) := by
  intro s hs
  obtain ⟨hw, hm, hst⟩ := hs
  simp only [evalStmt, evalHaltOp, padHiddenStack_zero, HaltOp.step, Frame.Exit.catchHalt, bind, Except.bind, Frame.State.popToNat,
    Frame.State.liftMachineValue, Machine.popToNat, Machine.pop, hst, Frame.State.chargeGas,
    Frame.State.liftMachine, Frame.State.withMachine]
  split
  · trivial
  · rename_i v hv
    split at hv
    · cases hv
    · rename_i st hst2
      cases hv
      split at hst2
      · cases hst2
      · rename_i m hc
        cases hst2
        obtain ⟨_, rfl⟩ := MemoryReadFacts.chargeGas_ok_inversion hc
        refine ⟨?_, hw⟩
        show (s.machine.memory.read a.toNat b.toNat).1 = out
        rw [read_rd, hm, h]

theorem st_require (hR : HaltOk R) {cond : EvmStmt} {err : String} {stk : List U256} {c : U256}
    (hc : c ≠ 0) (h : EvmHoare fns ctx rank 0 (St w0 F stk) (St w0 F (c :: stk)) R cond) :
    EvmHoare fns ctx rank 0 (St w0 F stk) (St w0 F stk) R (require cond err) :=
  hoare_seq h (hoare_ifNz_nonzero hR (Pt := St w0 F stk) (Qt := St w0 F stk)
    (fun _ hs => ⟨c, stk, hc, hs.2.2, fun _ k e => hs.keep k e⟩)
    (Tactics.hoare_skip (fun _ h => h))
    (fun _ _ ht k e => ht.keep k (e.trans ht.2.2)))

theorem st_mstoreConst (hR : HaltOk R) {val : EvmStmt} {stk : List U256} {x : U256}
    {G : Nat → UInt8} (a : Nat) (ha : (pushVal (pushNat a)).toNat = a)
    (h : EvmHoare fns ctx rank 0 (St w0 F stk) (St w0 G (x :: stk)) R val) :
    EvmHoare fns ctx rank 0 (St w0 F stk) (St w0 (upd G a x.toBytes) stk) R (mstore (pushNat a) val) := by
  have m := st_mstore (fns := fns) (ctx := ctx) (rank := rank) (w0 := w0) (F := G) hR
    (pushVal (pushNat a)) x stk
  rw [ha] at m
  exact hoare_seq h (hoare_seq (st_pushNat hR a _) m)


theorem st_shr (hR : HaltOk R) (x y : U256) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F (x :: y :: stk)) (St w0 F ((y >>> x.toNat) :: stk)) R
      (.prim (.coreOp 0x1c)) :=
  hoare_plain hR (op := .shr) (by decide) fun s hs s' h => by
    obtain ⟨⟨a, b⟩, rest', hst, hout, hmem, hw⟩ := word_post rfl h
    simp only [WordRow.binary, Words.toList] at hst hout
    rw [hs.2.2] at hst
    have e : x :: y :: stk = (a : U256) :: (b : U256) :: rest' := hst
    injection e with e1 e2
    injection e2 with e2 e3
    subst e1; subst e2; subst e3
    exact hs.keep ⟨hw, by rw [hmem]⟩ hout

private theorem halves_shr (x y : UInt32) :
    ((x.toUInt64 <<< 32) ||| y.toUInt64) >>> 32 = x.toUInt64 := by
  rw [← UInt64.toNat_inj]
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64]
  have e32 : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [e32, Nat.shiftRight_or_distrib]
  have h1 : y.toNat >>> 32 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by simpa using hy)
  have h2 : (x.toNat <<< 32 % 2 ^ 64) >>> 32 = x.toNat := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp at hx ⊢; omega), Nat.shiftRight_eq_div_pow,
      Nat.mul_div_cancel _ (by decide)]
  rw [h1, Nat.or_zero]
  exact h2

private theorem ofBytes_shr32 (a b c d e f g h : UInt8) :
    UInt64.ofBytes a b c d e f g h >>> 32 = UInt64.ofBytes 0 0 0 0 a b c d := by
  rw [UInt64.ofBytes_eq_halves, halves_shr, UInt64.ofBytes_eq_halves,
    show UInt32.ofBytes 0 0 0 0 = 0 by decide]
  simp

/-! ## Calls to the vault's 32-byte mapping views -/

/-- ABI calldata of `sig(key)` for a one-word argument: four selector bytes, then the key. -/
def viewCall (sig : String) (key : U256) : Bytes :=
  natToBytesBE 4 (abiSelector32 sig).toNat ++ key.toBytes

theorem viewCall_length (sig : String) (key : U256) : (viewCall sig key).length = 36 := by
  simp [viewCall, natToBytesBE, natToBytesBE_go_length, U256.length_toBytes]

theorem viewCall_key (sig : String) (key : U256) :
    Bytes.toU256 (List.sliceD (viewCall sig key) (pushVal (pushNat 4)).toNat 32 0) = key := by
  have h4 : (natToBytesBE 4 (abiSelector32 sig).toNat).length = 4 := by
    simp [natToBytesBE, natToBytesBE_go_length]
  rw [show (pushVal (pushNat 4)).toNat = 4 by decide, viewCall, List.sliceD,
    List.drop_left' h4, List.takeD_eq_self _ (U256.length_toBytes key).symm, U256.toU256_toBytes]

theorem selector_word (b0 b1 b2 b3 : UInt8) (key : U256) :
    Bytes.toU256 (List.sliceD ([b0, b1, b2, b3] ++ key.toBytes) 0 32 0) >>> (224 : Nat) =
      ((0, 0), (0, UInt64.ofBytes 0 0 0 0 b0 b1 b2 b3)) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := key
  simp only [List.sliceD, List.drop_zero, U256.toBytes, U128.toBytes, UInt64.toBytes,
    UInt32.toBytes, UInt16.toBytes, List.cons_append, List.nil_append]
  rw [List.takeD_eq_take _ (by simp)]
  simp only [List.take_succ_cons, List.take_zero, Bytes.toU256]
  rw [Bytes.toU256_go_eight_cons, Bytes.toU256_go_eight_cons, Bytes.toU256_go_eight_cons,
    Bytes.toU256_go_eight_cons]
  simp only [Bytes.toU256.go]
  show U256.shiftRight _ 224 = _
  simp only [U256.shiftRight]
  show ((0 : U128), U128.shiftRight (_, _) 96) = _
  simp [U128.shiftRight, ofBytes_shr32]
  rfl

/-- The selector the dispatcher stores, for a signature whose four selector bytes are given. -/
theorem viewCall_selector {sig : String} {b0 b1 b2 b3 : UInt8} (key : U256)
    (hb : natToBytesBE 4 (abiSelector32 sig).toNat = [b0, b1, b2, b3])
    (hv : ((0, 0), (0, UInt64.ofBytes 0 0 0 0 b0 b1 b2 b3)) = selVal sig) :
    Bytes.toU256 (List.sliceD (viewCall sig key) (pushVal (pushNat 0)).toNat 32 0) >>>
      (pushVal (pushNat 224)).toNat = selVal sig := by
  rw [viewCall, hb, show (pushVal (pushNat 0)).toNat = 0 by decide,
    show (pushVal (pushNat 224)).toNat = 224 by decide, selector_word]
  exact hv

/-- Both mapping views share their guards: no value and at least 36 bytes of calldata. -/
theorem st_guards (sig : String) (key : U256) (hcd : ctx.calldata = viewCall sig key)
    (hval : ctx.value = 0) (hR : HaltOk R) {Q : Frame.State → Prop} {r : EvmStmt}
    (hr : EvmHoare fns ctx rank 0 (St w0 F []) Q R r) :
    EvmHoare fns ctx rank 0 (St w0 F []) Q R
      (seqList [require (eIsZero eCallvalue) "TransferFailed()", requireCalldataMin 36, r]) := by
  have cds : EvmHoare fns ctx rank 0 (St w0 F [pushVal (pushNat 36)])
      (St w0 F [Nat.toU256 36, pushVal (pushNat 36)]) R eCalldataSize :=
    st_context hR (b := 0x36) (op := .calldatasize) (by decide) rfl
      (fun view h => by rw [h, hcd, viewCall_length]) _
  exact hoare_seq (st_require hR (c := U256.eqCheck ctx.value 0) (by rw [hval]; decide)
    (hoare_seq (st_context hR (b := 0x34) (op := .callvalue) (by decide) rfl (v := ctx.value)
      (fun view h => by rw [← h]) [])
      (st_unary hR (b := 0x15) (op := .iszero) (f := fun x => x.eqCheck 0) (cost := Gas.veryLow)
        (by decide) rfl _ [])))
    (st_require hR (by decide)
      (hoare_seq (hoare_seq (st_pushNat hR 36 []) (hoare_seq cds
        (st_binary hR (b := 0x10) (op := .lt) (f := U256.ltCheck) (cost := Gas.veryLow)
          (by decide) rfl _ _ [])))
        (st_unary hR (b := 0x15) (op := .iszero) (f := fun x => x.eqCheck 0) (cost := Gas.veryLow)
          (by decide) rfl _ [])) |> fun g => hoare_seq g hr)

/-- The recipient's word at `keccak256(key ‖ 100)`: `knownRoots[key]`, the root's commit time. -/
def rootWord (w0 : World) (ctx : CallContext) (key : U256) : U256 :=
  (Jaune.State.get w0.state ctx.recipient).storage.get
    (Bytes.keccak (key.toBytes ++ (Nat.toU256 vMapKnownRoots).toBytes))

/-- Loading `knownRoots[key]` with the key read from calldata offset 4. -/
theorem st_loadRoot (sig : String) (key : U256) (hcd : ctx.calldata = viewCall sig key)
    (hR : HaltOk R) (stk : List U256) :
    EvmHoare fns ctx rank 0 (St w0 F stk)
      (St w0 (upd (upd F 3840 key.toBytes) 3872 (Nat.toU256 vMapKnownRoots).toBytes)
        (rootWord w0 ctx key :: stk)) R
      (eSloadMap (eCalldataLoad (pushNat 4)) vMapKnownRoots) := by
  have key4 := st_calldataload (fns := fns) (ctx := ctx) (rank := rank) (w0 := w0) (F := F) hR
    (pushVal (pushNat 4)) stk
  rw [hcd, viewCall_key] at key4
  have slot := hoare_seq (st_mstoreConst hR 3840 (by decide) (hoare_seq (st_pushNat hR 4 _) key4))
    (hoare_seq (st_mstoreConst hR 3872 (by decide) (st_pushNat hR 100 _))
      (hoare_seq (st_pushNat hR 64 _) (hoare_seq (st_pushNat hR 3840 _) (st_keccak hR _ _ _))))
  rw [show (pushVal (pushNat 3840)).toNat = 3840 by decide,
    show (pushVal (pushNat 64)).toNat = 64 by decide,
    rd_upd_pair _ _ _ _ (U256.length_toBytes _) (U256.length_toBytes _),
    show pushVal (pushNat 100) = Nat.toU256 vMapKnownRoots by decide] at slot
  exact hoare_seq slot (st_sload hR _ _)

/-- `returnWords [w]` returns `w`'s value. -/
theorem st_returnWord {w : EvmStmt} {G : Nat → UInt8} {x : U256}
    (h : EvmHoare fns ctx rank 0 (St w0 F []) (St w0 G [x]) (ViewExit x.toBytes w0) w) :
    EvmHoare fns ctx rank 0 (St w0 F []) (fun _ => False) (ViewExit x.toBytes w0)
      (returnWords [w]) := by
  have hR := viewExit_haltOk x.toBytes w0
  show EvmHoare _ _ _ _ _ _ _ (seqList [mstore (pushNat 3072) w, pushNat 32, pushNat 3072, .halt .returnOp])
  refine hoare_seq (st_mstoreConst hR 3072 (by decide) h)
    (hoare_seq (st_pushNat hR 32 _) (hoare_seq (st_pushNat hR 3072 _) (st_return _ _ [] ?_)))
  rw [show (pushVal (pushNat 3072)).toNat = 3072 by decide,
    show (pushVal (pushNat 32)).toNat = 32 by decide]
  exact rd_upd_same _ _ _

def knownRootsBody : EvmStmt :=
  seqList [require (eIsZero eCallvalue) "TransferFailed()", requireCalldataMin 36,
    returnWords [eNe (eSloadMap (eCalldataLoad (pushNat 4)) vMapKnownRoots) (pushNat 0)]]

def rootTimestampBody : EvmStmt :=
  seqList [require (eIsZero eCallvalue) "TransferFailed()", requireCalldataMin 36,
    returnWords [eSloadMap (eCalldataLoad (pushNat 4)) vMapKnownRoots]]

/-- `knownRoots(key)` returns one exactly when `knownRoots[key]` is nonzero. -/
def knownRootsWord (w0 : World) (ctx : CallContext) (key : U256) : U256 :=
  U256.eqCheck (U256.eqCheck (rootWord w0 ctx key) 0) 0

theorem knownRoots_body (key : U256) (hcd : ctx.calldata = viewCall "knownRoots(bytes32)" key)
    (hval : ctx.value = 0) :
    EvmHoare fns ctx rank 0 (St w0 F []) (fun _ => False)
      (ViewExit (knownRootsWord w0 ctx key).toBytes w0) knownRootsBody := by
  have hR := viewExit_haltOk (knownRootsWord w0 ctx key).toBytes w0
  have h := hoare_seq (hoare_seq
      (st_pushNat (fns := fns) (ctx := ctx) (rank := rank) (w0 := w0) (F := F) hR 0 [])
      (hoare_seq (st_loadRoot _ key hcd hR _) (st_binary hR (b := 0x14) (op := .eq)
        (f := U256.eqCheck) (cost := Gas.veryLow) (by decide) rfl _ _ [])))
    (st_unary hR (b := 0x15) (op := .iszero) (f := fun x => x.eqCheck 0) (cost := Gas.veryLow)
      (by decide) rfl _ [])
  rw [show pushVal (pushNat 0) = 0 from rfl] at h
  exact st_guards _ key hcd hval hR (st_returnWord h)

theorem rootTimestamp_body (key : U256)
    (hcd : ctx.calldata = viewCall "rootTimestamp(bytes32)" key) (hval : ctx.value = 0) :
    EvmHoare fns ctx rank 0 (St w0 F []) (fun _ => False)
      (ViewExit (rootWord w0 ctx key).toBytes w0) rootTimestampBody := by
  have hR := viewExit_haltOk (rootWord w0 ctx key).toBytes w0
  exact st_guards _ key hcd hval hR (st_returnWord (st_loadRoot _ key hcd hR []))


/-! ## From the first byte of the emitted vault -/

theorem main_of {sig : String} {body : EvmStmt}
    (hm : ∃ L fb, dreggFiVaultProg.main = selectorDispatch L fb ∧
      firstMatch (selVal sig) L = some body)
    {b0 b1 b2 b3 : UInt8} (hb : natToBytesBE 4 (abiSelector32 sig).toNat = [b0, b1, b2, b3])
    (hv : ((0, 0), (0, UInt64.ofBytes 0 0 0 0 b0 b1 b2 b3)) = selVal sig)
    (key : U256) (hcd : ctx.calldata = viewCall sig key) {out : Bytes}
    (hbody : ∀ G, EvmHoare fns ctx rank 0 (St w0 G []) (fun _ => False) (ViewExit out w0) body) :
    EvmHoare fns ctx rank 0 (fun s => s.world = w0 ∧ s.machine.stack = []) (fun _ => False)
      (ViewExit out w0) dreggFiVaultProg.main := by
  have hR := viewExit_haltOk out w0
  obtain ⟨L, fb, hmain, hfm⟩ := hm
  rw [hmain]
  intro s hs
  refine (?_ : EvmHoare fns ctx rank 0 (St w0 (mb s.machine.memory) []) (fun _ => False)
    (ViewExit out w0) (selectorDispatch L fb)) s ⟨hs.1, rfl, hs.2⟩
  generalize mb s.machine.memory = G
  have cds : EvmHoare fns ctx rank 0 (St w0 G [pushVal (pushNat 4)])
      (St w0 G [Nat.toU256 36, pushVal (pushNat 4)]) (ViewExit out w0) eCalldataSize :=
    st_context hR (b := 0x36) (op := .calldatasize) (by decide) rfl
      (fun view h => by rw [h, hcd, viewCall_length]) _
  have cd0 := st_calldataload (fns := fns) (ctx := ctx) (rank := rank) (w0 := w0) (F := G) hR
    (pushVal (pushNat 0)) []
  have sel := hoare_seq (hoare_seq (st_pushNat hR 0 []) cd0)
    (hoare_seq (st_pushNat hR 224 _) (st_shr hR _ _ []))
  rw [hcd, viewCall_selector key hb hv] at sel
  have dsp := dispatch_body (fns := fns) (ctx := ctx) (rank := rank) (w0 := w0) hR
    (rd_upd_same G 0 (selVal sig).toBytes) fb (hbody _) L hfm
  refine hoare_seq (hoare_seq (st_pushNat hR 4 []) (hoare_seq cds
      (st_binary hR (b := 0x10) (op := .lt) (f := U256.ltCheck) (cost := Gas.veryLow)
        (by decide) rfl _ _ [])))
    (hoare_ifNz_zero hR (Pe := St w0 G []) ?_
      (hoare_seq (st_mstoreConst hR 0 (by decide) sel) dsp) (fun _ _ f => f.elim))
  intro t ht
  refine ⟨[], ?_, fun u k e => ht.keep k e⟩
  rw [ht.2.2]
  decide

set_option maxRecDepth 200000 in
theorem knownRoots_route : ∃ L fb, dreggFiVaultProg.main = selectorDispatch L fb ∧
    firstMatch (selVal "knownRoots(bytes32)") L = some knownRootsBody :=
  ⟨_, _, rfl, rfl⟩

set_option maxRecDepth 200000 in
theorem rootTimestamp_route : ∃ L fb, dreggFiVaultProg.main = selectorDispatch L fb ∧
    firstMatch (selVal "rootTimestamp(bytes32)") L = some rootTimestampBody :=
  ⟨_, _, rfl, rfl⟩

set_option maxRecDepth 100000 in
theorem knownRoots_bytes :
    natToBytesBE 4 (abiSelector32 "knownRoots(bytes32)").toNat = [78, 115, 218, 125] := by decide

set_option maxRecDepth 100000 in
theorem rootTimestamp_bytes :
    natToBytesBE 4 (abiSelector32 "rootTimestamp(bytes32)").toNat = [246, 63, 125, 139] := by decide

theorem viewExit_obs {out : Bytes} {w0 : World} (e₁ e₂ : Except Fault Frame.Exit)
    (h : ExitObsEq e₁ e₂) (h2 : ViewExit out w0 e₂) : ViewExit out w0 e₁ := by
  rcases e₁ with f₁ | x₁ <;> rcases e₂ with f₂ | x₂
  · exact h2.elim
  · cases x₂ <;> exact h.elim
  · cases x₁ <;> exact h.elim
  · cases x₁ <;> cases x₂ <;> first | exact h.elim | skip
    · exact ⟨h.1.trans h2.1, h.2.world.trans h2.2⟩
    · exact h2.elim
    · trivial

set_option maxRecDepth 100000 in
theorem knownRoots_sel :
    (((0, 0), (0, UInt64.ofBytes 0 0 0 0 78 115 218 125)) : U256) = selVal "knownRoots(bytes32)" := by
  rfl

set_option maxRecDepth 100000 in
theorem rootTimestamp_sel :
    (((0, 0), (0, UInt64.ofBytes 0 0 0 0 246 63 125 139)) : U256) = selVal "rootTimestamp(bytes32)" := by
  rfl

/-- **A `knownRoots(bytes32)` call of the emitted vault, from its first byte.**
    Run the bytes `EvmProg.compile` returns for `dreggFiVaultProg` in Jaune from
    `pc = 0` with an empty stack and any memory, gas and world, on the calldata
    `selector ‖ key` with zero value. The frame either halts exceptionally (out of
    gas, a stack limit) or returns exactly the word that is `1` when
    `knownRoots[key]` is nonzero and `0` otherwise, with the world unchanged.
    It never reverts and never returns anything else. -/
theorem knownRoots_call (code : ByteArray) (hComp : dreggFiVaultProg.compile = .ok code)
    (ctx : CallContext) (hCode : ctx.code = code) (key : U256)
    (hcd : ctx.calldata = viewCall "knownRoots(bytes32)" key) (hval : ctx.value = 0)
    (s : Frame.State) (hEmpty : s.machine.stack = []) :
    ViewExit (knownRootsWord s.world ctx key).toBytes s.world (Frame.run ⟨0, ctx, s⟩) :=
  Tactics.hoare_to_jaune_run hComp hCode viewExit_obs (fun _ f => f.elim)
    (main_of knownRoots_route knownRoots_bytes knownRoots_sel key hcd
      (fun _ => knownRoots_body key hcd hval)) s hEmpty ⟨rfl, hEmpty⟩

/-- **A `rootTimestamp(bytes32)` call of the emitted vault, from its first byte.**
    Same setting: an exceptional halt, or a return of exactly `knownRoots[key]`
    with the world unchanged. -/
theorem rootTimestamp_call (code : ByteArray) (hComp : dreggFiVaultProg.compile = .ok code)
    (ctx : CallContext) (hCode : ctx.code = code) (key : U256)
    (hcd : ctx.calldata = viewCall "rootTimestamp(bytes32)" key) (hval : ctx.value = 0)
    (s : Frame.State) (hEmpty : s.machine.stack = []) :
    ViewExit (rootWord s.world ctx key).toBytes s.world (Frame.run ⟨0, ctx, s⟩) :=
  Tactics.hoare_to_jaune_run hComp hCode viewExit_obs (fun _ f => f.elim)
    (main_of rootTimestamp_route rootTimestamp_bytes rootTimestamp_sel key hcd
      (fun _ => rootTimestamp_body key hcd hval)) s hEmpty ⟨rfl, hEmpty⟩

private theorem toBytes_inj {x y : U256} (h : x.toBytes = y.toBytes) : x = y := by
  rw [← U256.toU256_toBytes x, h, U256.toU256_toBytes]

private theorem eqCheck_flag (v : U256) :
    U256.eqCheck (U256.eqCheck v 0) 0 = 1 ↔ v.toNat ≠ 0 := by
  have z : (0 : U256).toNat = 0 := rfl
  constructor
  · intro h hv
    have : v = 0 := U256.toNat_inj _ _ (hv.trans z.symm)
    rw [this] at h
    exact absurd h (by decide)
  · intro hv
    have : v ≠ 0 := fun e => hv (e ▸ z)
    simp [U256.eqCheck, this]

/-- **Freshness from two returned calls.** Two calls of the emitted vault from
    `pc = 0`, `knownRoots(key)` and `rootTimestamp(key)`, in frames whose
    recipients agree on `knownRoots[key]`. Whenever both return, the reader's test
    "membership is one and the stamp `w` satisfies `w ≤ now ≤ w + age`" holds
    exactly when `Lift.interval now age` holds for the stored word. -/
theorem fresh_of_returns (code : ByteArray) (hComp : dreggFiVaultProg.compile = .ok code)
    (key : U256) (flagCtx timeCtx : CallContext)
    (hfc : flagCtx.code = code) (htc : timeCtx.code = code)
    (hfd : flagCtx.calldata = viewCall "knownRoots(bytes32)" key)
    (htd : timeCtx.calldata = viewCall "rootTimestamp(bytes32)" key)
    (hfv : flagCtx.value = 0) (htv : timeCtx.value = 0)
    (flagState timeState : Frame.State)
    (hfe : flagState.machine.stack = []) (hte : timeState.machine.stack = [])
    (same : rootWord flagState.world flagCtx key = rootWord timeState.world timeCtx key)
    {flagOut timeOut : Bytes} {flagEnd timeEnd : Frame.State}
    (flagRun : Frame.run ⟨0, flagCtx, flagState⟩ = .ok (.finished flagOut flagEnd))
    (timeRun : Frame.run ⟨0, timeCtx, timeState⟩ = .ok (.finished timeOut timeEnd))
    (now age : Nat) :
    (flagOut = (1 : U256).toBytes ∧
      ∃ w : U256, timeOut = w.toBytes ∧ w.toNat ≤ now ∧ now ≤ w.toNat + age) ↔
    Lift.interval now age (rootWord timeState.world timeCtx key).toNat := by
  have hf := knownRoots_call code hComp flagCtx hfc key hfd hfv flagState hfe
  have ht := rootTimestamp_call code hComp timeCtx htc key htd htv timeState hte
  rw [flagRun] at hf
  rw [timeRun] at ht
  have hf1 : flagOut = (knownRootsWord flagState.world flagCtx key).toBytes := hf.1
  have ht1 : timeOut = (rootWord timeState.world timeCtx key).toBytes := ht.1
  rw [hf1, ht1]
  unfold knownRootsWord
  rw [same]
  generalize rootWord timeState.world timeCtx key = v
  unfold Lift.interval
  constructor
  · rintro ⟨h1, w, hw, lo, hi⟩
    have e := toBytes_inj hw
    rw [← e] at lo hi
    have nz := (eqCheck_flag v).mp (toBytes_inj h1)
    exact ⟨Nat.max_le.mpr ⟨Nat.pos_of_ne_zero nz, by omega⟩, lo⟩
  · rintro ⟨lower, upper⟩
    have nz : v.toNat ≠ 0 := by have := (Nat.max_le.mp lower).1; omega
    exact ⟨by rw [(eqCheck_flag v).mpr nz], v, rfl, upper, by have := (Nat.max_le.mp lower).2; omega⟩

#assert_std_axioms knownRoots_call rootTimestamp_call fresh_of_returns

end Dreggference.Evm.ViewCall
