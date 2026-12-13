-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Dsl

/-!
# Structured EVM Compiler Soundness Support Lemmas (`Dreggference.Evm.CompileSoundAux`)

Establishes:
1. Instruction byte-width, `PUSH2` big-endian immediate decoding, and structural `wfCode`
   preservation for `emitStmt` and `emitFnsFrom`.
2. Compositional code-slice & `JUMPDEST` lookup predicates (`CodeAt`).
3. Stack-suffix invariance (`execCoreOpcode_append_stack`) showing every statically checked
   `PrimOp` leaves hidden caller stack frames `[retPc] ++ callerStack` completely untouched.
4. Gas monotonicity (`evalStmt_gas_le`) and loop fuel-independence (`evalWhileLoop_fuel_irrelevant`).
-/

namespace Dreggference.Evm

set_option autoImplicit false

/-! ## 1. `PUSH2` Immediate Decoding & `wfCode` Preservation -/

theorem encodePush2_length (target : Nat) : (encodePush2 target).length = 3 := rfl

theorem encodePush2_wfCode (target : Nat) : wfCode (encodePush2 target) = true := rfl

private theorem nat_shiftLeft8_lor_eq {a b : Nat} (hb : b < 256) :
    (a <<< 8) ||| b = 256 * a + b := by
  apply Nat.eq_of_testBit_eq
  intro m
  have hbPow : b < 2 ^ 8 := hb
  have hRhs : (256 * a + b).testBit m = (2 ^ 8 * a + b).testBit m := rfl
  rw [hRhs, Nat.testBit_two_pow_mul_add a hbPow, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hm : m < 8
  · have hNotGe : ¬ (m ≥ 8) := by omega
    simp [hm, hNotGe]
  · have hGe : m ≥ 8 := by omega
    have hbFalse : b.testBit m = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hbPow (Nat.pow_le_pow_right (by decide) hGe))
    simp [hm, hGe, hbFalse]

theorem encodePush2_decode_word {target : Nat} (hLt : target < 65536) :
    bytesToWordBE [UInt8.ofNat ((target / 256) % 256), UInt8.ofNat (target % 256)] =
      BitVec.ofNat 256 target := by
  unfold bytesToWordBE
  simp only [List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, UInt8.toNat_ofNat']
  have h1 : (target / 256) % 256 < 256 := Nat.mod_lt _ (by decide)
  have h2 : target % 256 < 256 := Nat.mod_lt _ (by decide)
  have hPow : 65536 < 2 ^ 256 := by decide
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hDivLt : target / 256 < 256 := by omega
  rw [Nat.mod_eq_of_lt hDivLt]
  have h0 : ((0 % 2 ^ 256) <<< 8) % 2 ^ 256 ||| (target / 256) % 2 ^ 256 = target / 256 := by
    rw [Nat.mod_eq_of_lt (by omega : target / 256 < 2 ^ 256)]
    simp
  rw [h0]
  have hShiftMod : ((target / 256) <<< 8) % 2 ^ 256 = (target / 256) <<< 8 := by
    have : (target / 256) <<< 8 = (target / 256) * 256 := Nat.shiftLeft_eq _ 8
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  rw [hShiftMod, Nat.mod_eq_of_lt (by omega : target % 256 < 2 ^ 256)]
  rw [nat_shiftLeft8_lor_eq h2]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hLt hPow)]
  have := Nat.div_add_mod target 256
  omega

theorem encodePush2_word_toNat {target : Nat} (hLt : target < 65536) :
    (BitVec.ofNat 256 target).toNat = target := by
  rw [BitVec.toNat_ofNat]
  have hPow : 65536 < 2 ^ 256 := by decide
  exact Nat.mod_eq_of_lt (Nat.lt_trans hLt hPow)

theorem isAllowedCoreOp_not_push_or_ctrl {op : UInt8} (h : isAllowedCoreOp op = true) :
    (0x60 ≤ op && op ≤ 0x7f) = false ∧
    (op == 0x00) = false ∧
    (op == 0x38) = false ∧
    (op == 0x39) = false ∧
    (op == 0x56) = false ∧
    (op == 0x57) = false ∧
    (op == 0x58) = false ∧
    (op == 0x5b) = false ∧
    (op == 0xf3) = false ∧
    (op == 0xfd) = false ∧
    (op == 0xfe) = false := by
  revert h op
  decide

private theorem wfCodeAux_exact_len : ∀ (bs : List UInt8), wfCodeAux bs.length bs = true
  | [] => rfl
  | _ :: tl => wfCodeAux_exact_len tl

theorem pushOpcode_range_and_len {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ 32) :
    let opB : UInt8 := UInt8.ofNat (0x5f + k)
    (0x60 ≤ opB && opB ≤ 0x7f) = true ∧ (opB - 0x5f).toNat = k := by
  match k, h1, h2 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _
  | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _
  | 17, _, _ | 18, _, _ | 19, _, _ | 20, _, _ | 21, _, _ | 22, _, _ | 23, _, _ | 24, _, _
  | 25, _, _ | 26, _, _ | 27, _, _ | 28, _, _ | 29, _, _ | 30, _, _ | 31, _, _ | 32, _, _ =>
    decide
  | 0, h, _ => exact absurd h (by decide)
  | n + 33, _, h => exact absurd h (by omega)

theorem encodePrimOp_wfCode {p : PrimOp} {hIn hOut : Nat}
    (hStep : primOpStepStack p hIn = .ok hOut) :
    wfCode (encodePrimOp p) = true := by
  cases p with
  | coreOp op =>
    dsimp only [primOpStepStack] at hStep
    cases hSpec : coreOpStackSpec op with
    | none => rw [hSpec] at hStep; cases hStep
    | some _ =>
      have hAllow : isAllowedCoreOp op = true := by unfold isAllowedCoreOp; simp [hSpec]
      have hNotPush := (isAllowedCoreOp_not_push_or_ctrl hAllow).1
      unfold encodePrimOp wfCode wfCodeAux
      simp [hNotPush]; rfl
  | pushBytes bs =>
    unfold primOpStepStack at hStep
    by_cases hLen : (1 ≤ bs.length && bs.length ≤ 32) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hLen
      obtain ⟨hRange, hSub⟩ := pushOpcode_range_and_len hLen.1 hLen.2
      unfold encodePrimOp wfCode wfCodeAux
      simp only [hRange, ↓reduceIte, hSub]
      exact wfCodeAux_exact_len bs
    · simp [hLen] at hStep

theorem encodeHaltOp_wfCode (hop : HaltOp) : wfCode (encodeHaltOp hop) = true := by
  cases hop <;> rfl

theorem emitStmt_length (fnOffsets : Array Nat) :
    ∀ (s : EvmStmt) (pc : Nat), (emitStmt fnOffsets s pc).length = stmtByteSize s
  | .skip, _ => rfl
  | .prim _, _ => rfl
  | .halt hop, _ => by cases hop <;> rfl
  | .seq s1 s2, pc => by
    simp only [emitStmt, List.length_append, emitStmt_length fnOffsets s1,
      emitStmt_length fnOffsets s2, stmtByteSize]
  | .ifNz t e, pc => by
    simp only [emitStmt, List.length_append, List.length_cons, List.length_nil,
      encodePush2_length, emitStmt_length fnOffsets t, emitStmt_length fnOffsets e, stmtByteSize]
    omega
  | .whileNz c b, pc => by
    simp only [emitStmt, List.length_append, List.length_cons, List.length_nil,
      encodePush2_length, emitStmt_length fnOffsets c, emitStmt_length fnOffsets b, stmtByteSize]
    omega
  | .callFn _, _ => rfl

theorem emitStmt_wfCode (fnOffsets : Array Nat) {fnBound : Nat} :
    ∀ (s : EvmStmt) (h : Nat) (out : Option Nat),
      checkStmtStack fnBound s h = .ok out →
      ∀ (pc : Nat), wfCode (emitStmt fnOffsets s pc) = true
  | .skip, _, _, _, _ => rfl
  | .prim p, h, _, hOk, _ => by
    unfold checkStmtStack at hOk
    cases hp : primOpStepStack p h with
    | error _ => rw [hp] at hOk; cases hOk
    | ok _ => exact encodePrimOp_wfCode hp
  | .halt hop, _, _, _, _ => encodeHaltOp_wfCode hop
  | .seq s1 s2, h, out, hOk, pc => by
    unfold checkStmtStack at hOk
    cases h1 : checkStmtStack fnBound s1 h with
    | error _ => rw [h1] at hOk; cases hOk
    | ok o1 =>
      rw [h1] at hOk; dsimp only [Bind.bind, Except.bind] at hOk
      cases o1 with
      | none => cases hOk
      | some hMid =>
        exact wfCode_append (emitStmt_wfCode fnOffsets s1 h _ h1 pc)
          (emitStmt_wfCode fnOffsets s2 hMid out hOk _)
  | .ifNz t e, h, _, hOk, pc => by
    unfold checkStmtStack at hOk
    by_cases hh : h < 1
    · simp [hh] at hOk
    · simp only [hh, ↓reduceIte] at hOk
      cases ht : checkStmtStack fnBound t (h - 1) with
      | error _ => rw [ht] at hOk; cases hOk
      | ok rt =>
        rw [ht] at hOk; dsimp only [Bind.bind, Except.bind] at hOk
        cases he : checkStmtStack fnBound e (h - 1) with
        | error _ => rw [he] at hOk; cases hOk
        | ok re =>
          unfold emitStmt; dsimp only; simp only [List.append_assoc]
          refine wfCode_append (rfl : wfCode [0x15] = true) ?_
          refine wfCode_append (encodePush2_wfCode _) ?_
          refine wfCode_append (rfl : wfCode [0x57] = true) ?_
          refine wfCode_append (emitStmt_wfCode fnOffsets t (h - 1) rt ht _) ?_
          refine wfCode_append (encodePush2_wfCode _) ?_
          refine wfCode_append (rfl : wfCode [0x56, 0x5b] = true) ?_
          exact wfCode_append (emitStmt_wfCode fnOffsets e (h - 1) re he _) rfl
  | .whileNz c b, h, _, hOk, pc => by
    unfold checkStmtStack at hOk
    cases hc : checkStmtStack fnBound c h with
    | error _ => rw [hc] at hOk; cases hOk
    | ok rc =>
      rw [hc] at hOk; dsimp only [Bind.bind, Except.bind] at hOk
      cases rc with
      | none => cases hOk
      | some hCond =>
        by_cases hNe : (hCond != h + 1) = true
        · simp [hNe] at hOk
        · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hb : checkStmtStack fnBound b h with
          | error _ => rw [hb] at hOk; cases hOk
          | ok rb =>
            unfold emitStmt; dsimp only; simp only [List.append_assoc]
            refine wfCode_append (rfl : wfCode [0x5b] = true) ?_
            refine wfCode_append (emitStmt_wfCode fnOffsets c h (some hCond) hc _) ?_
            refine wfCode_append (rfl : wfCode [0x15] = true) ?_
            refine wfCode_append (encodePush2_wfCode _) ?_
            refine wfCode_append (rfl : wfCode [0x57] = true) ?_
            refine wfCode_append (emitStmt_wfCode fnOffsets b h rb hb _) ?_
            exact wfCode_append (encodePush2_wfCode _) rfl
  | .callFn _, _, _, _, _ => by
    unfold emitStmt; dsimp only; simp only [List.append_assoc]
    refine wfCode_append (encodePush2_wfCode _) ?_
    exact wfCode_append (encodePush2_wfCode _) rfl

/-! ## 2. Compositional Code-Slice & `JUMPDEST` Lookup Predicate (`CodeAt`) -/

structure CodeAt (code : ByteArray) (jd : Array Bool) (basePc : Nat) (frag : List UInt8) : Type where
  pre      : List UInt8
  suf      : List UInt8
  eqBytes  : code.data.toList = pre ++ frag ++ suf
  preLen   : pre.length = basePc
  wfPre    : wfCode pre = true
  wfFrag   : wfCode frag = true
  eqJd     : jd = scanJumpDests code
  sizeCap  : code.size ≤ maxCodeSize

def CodeAt.sub {code : ByteArray} {jd : Array Bool} {basePc : Nat}
    {a b c : List UInt8}
    (h : CodeAt code jd basePc (a ++ b ++ c))
    (hwa : wfCode a = true) (hwb : wfCode b = true) :
    CodeAt code jd (basePc + a.length) b where
  pre     := h.pre ++ a
  suf     := c ++ h.suf
  eqBytes := by rw [h.eqBytes]; simp [List.append_assoc]
  preLen  := by simp [h.preLen]
  wfPre   := wfCode_append h.wfPre hwa
  wfFrag  := hwb
  eqJd    := h.eqJd
  sizeCap := h.sizeCap

theorem CodeAt.offset_lt_65536 {code : ByteArray} {jd : Array Bool} {basePc : Nat}
    {frag : List UInt8} (h : CodeAt code jd basePc frag) :
    basePc + frag.length < 65536 := by
  have hSz : code.data.toList.length ≤ maxCodeSize := by
    rcases code with ⟨⟨lst⟩⟩; exact h.sizeCap
  rw [h.eqBytes] at hSz
  simp only [List.length_append, h.preLen] at hSz
  unfold maxCodeSize at hSz
  omega

private theorem readByteZeroPad_eq_of_toList {code : ByteArray} {pre suf : List UInt8} {b : UInt8} :
    code.data.toList = pre ++ (b :: suf) → readByteZeroPad code pre.length = b := by
  intro hEq
  rcases code with ⟨⟨lst⟩⟩
  unfold readByteZeroPad
  have hSzEq : (ByteArray.mk (Array.mk lst)).size = lst.length := rfl
  change lst = pre ++ (b :: suf) at hEq
  have hLt : pre.length < (ByteArray.mk (Array.mk lst)).size := by
    rw [hSzEq, hEq]; simp
  simp only [hLt, ↓reduceIte]
  have hGet : lst[pre.length]? = some b := by
    rw [hEq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  change (lst.toArray)[pre.length]! = b
  rw [getElem!_def, List.getElem?_toArray, hGet]

theorem CodeAt.readHead {code : ByteArray} {jd : Array Bool} {basePc : Nat}
    {b : UInt8} {rest : List UInt8} (h : CodeAt code jd basePc (b :: rest)) :
    readByteZeroPad code basePc = b := by
  rcases h with ⟨pre, suf, eqBytes, preLen, _, _, _, _⟩
  rw [← preLen]
  exact readByteZeroPad_eq_of_toList (suf := rest ++ suf) (by rw [eqBytes]; simp [List.append_assoc])

theorem CodeAt.readSliceAfterHead {code : ByteArray} {jd : Array Bool} {basePc : Nat}
    {op : UInt8} {imm rest : List UInt8}
    (h : CodeAt code jd basePc (op :: (imm ++ rest))) :
    readSliceZeroPad code (basePc + 1) imm.length = imm := by
  rcases h with ⟨pre, suf, eqBytes, preLen, _, _, _, _⟩
  unfold readSliceZeroPad
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    have hSplit : imm = imm.take i ++ (imm[i] :: imm.drop (i + 1)) := by
      have h1 : imm = imm.take i ++ imm.drop i := (List.take_append_drop i imm).symm
      have h2 : imm.drop i = imm[i] :: imm.drop (i + 1) := List.drop_eq_getElem_cons hi2
      rw [← h2]; exact h1
    have hCodeEq : code.data.toList =
        (pre ++ [op] ++ imm.take i) ++ (imm[i] :: (imm.drop (i + 1) ++ rest ++ suf)) := by
      have hL : imm ++ (rest ++ suf) =
          imm.take i ++ (imm[i] :: (imm.drop (i + 1) ++ (rest ++ suf))) := by
        have h1 := congrArg (· ++ (rest ++ suf)) hSplit
        simp only [List.append_assoc] at h1
        exact h1
      have hEq2 : code.data.toList = pre ++ (op :: (imm ++ (rest ++ suf))) := by
        simpa only [List.append_assoc, List.cons_append] using eqBytes
      rw [hEq2, hL]
      simp [List.append_assoc]
    have hLenEq : (pre ++ [op] ++ imm.take i).length = basePc + 1 + i := by
      simp [preLen, Nat.min_eq_left (Nat.le_of_lt hi2)]
      omega
    rw [← hLenEq]
    exact readByteZeroPad_eq_of_toList hCodeEq

theorem CodeAt.isJumpDest {code : ByteArray} {jd : Array Bool} {basePc : Nat}
    {rest : List UInt8} (h : CodeAt code jd basePc (0x5b :: rest)) :
    isValidJumpDest jd basePc = true := by
  rcases h with ⟨pre, suf, eqBytes, preLen, wfPre, _, eqJd, _⟩
  unfold isValidJumpDest
  rw [eqJd]
  unfold scanJumpDests
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  have hScan : scanJumpDestsList code.data.toList =
      scanJumpDestsList pre ++ (true :: scanJumpDestsList (rest ++ suf)) := by
    have hEq : code.data.toList = pre ++ (0x5b :: (rest ++ suf)) := by
      rw [eqBytes]; simp [List.append_assoc]
    rw [hEq, scanJumpDestsList_append wfPre]
    rfl
  have hPreScanLen : (scanJumpDestsList pre).length = basePc := by
    rw [scanJumpDestsList_length, preLen]
  rw [hScan, ← hPreScanLen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-! ## 3. Stack-Suffix Invariance (`execCoreOpcode_append_stack`) & Single-Step Byte Lemmas -/

theorem pushWordCap_append_stack {v : Word} {cost : Nat} {cs : CoreState} {below : List Word}
    (hBelow : below.length ≤ maxStackDepth) :
    pushWordCap maxStackDepth v cost { cs with stack := cs.stack ++ below } =
      (pushWordCap (maxStackDepth - below.length) v cost cs).map
        (fun cs' => { cs' with stack := cs'.stack ++ below }) := by
  unfold pushWordCap
  dsimp only
  rw [List.length_append]
  have hEquiv : (cs.stack.length + below.length < maxStackDepth) ↔
      (cs.stack.length < maxStackDepth - below.length) := by omega
  by_cases hG : cost ≤ cs.gas
  · by_cases hS : cs.stack.length < maxStackDepth - below.length
    · have hS' : cs.stack.length + below.length < maxStackDepth := hEquiv.mpr hS
      simp [hG, hS, hS']
    · have hS' : ¬ (cs.stack.length + below.length < maxStackDepth) := fun hc => hS (hEquiv.mp hc)
      simp [hG, hS, hS']
  · simp [hG]

private theorem pushWordCap_map_pair_append_stack {v : Word} {cost : Nat}
    {w : WorldState} {cs : CoreState} {below : List Word}
    (hBelow : below.length ≤ maxStackDepth) :
    (pushWordCap maxStackDepth v cost { cs with stack := cs.stack ++ below }).map (w, ·) =
      ((pushWordCap (maxStackDepth - below.length) v cost cs).map (w, ·)).map
        (fun (w', cs') => (w', { cs' with stack := cs'.stack ++ below })) ∧
    (∀ w' cs',
      (pushWordCap (maxStackDepth - below.length) v cost cs).map (w, ·) = some (w', cs') →
      cs'.stack.length = cs.stack.length - 0 + 1) := by
  rw [pushWordCap_append_stack hBelow, Option.map_map, Option.map_map]
  cases hp : pushWordCap (maxStackDepth - below.length) v cost cs with
  | none => simp
  | some c1 =>
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Prod.mk.injEq, true_and]
    intro w' cs' ⟨_, hc⟩; subst hc
    unfold pushWordCap at hp
    by_cases hOk : (cost ≤ cs.gas && cs.stack.length < maxStackDepth - below.length) = true
    · simp only [hOk, ↓reduceIte, Option.some.injEq] at hp; subst hp; simp
    · simp [hOk] at hp

private theorem binPureOp_append_stack {cost : Nat} {f : Word → Word → Word}
    {w : WorldState} {cs : CoreState} {below : List Word}
    (hPops : 2 ≤ cs.stack.length) :
    binPureOp cost f w { cs with stack := cs.stack ++ below } =
      (binPureOp cost f w cs).map (fun (w', cs') => (w', { cs' with stack := cs'.stack ++ below })) ∧
    (∀ w' cs', binPureOp cost f w cs = some (w', cs') → cs'.stack.length = cs.stack.length - 2 + 1) := by
  rcases cs with ⟨stk, mem, aw, gas, rd⟩
  rcases stk with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at hPops
  · simp at hPops
  · unfold binPureOp; dsimp only [List.cons_append]
    by_cases hG : cost ≤ gas
    · simp only [hG, ↓reduceIte, Option.map_some, List.cons_append, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp
    · simp [hG]

private theorem unPureOp_append_stack {cost : Nat} {f : Word → Word}
    {w : WorldState} {cs : CoreState} {below : List Word}
    (hPops : 1 ≤ cs.stack.length) :
    unPureOp cost f w { cs with stack := cs.stack ++ below } =
      (unPureOp cost f w cs).map (fun (w', cs') => (w', { cs' with stack := cs'.stack ++ below })) ∧
    (∀ w' cs', unPureOp cost f w cs = some (w', cs') → cs'.stack.length = cs.stack.length - 1 + 1) := by
  rcases cs with ⟨stk, mem, aw, gas, rd⟩
  rcases stk with _ | ⟨a, r⟩
  · simp at hPops
  · unfold unPureOp; dsimp only [List.cons_append]
    by_cases hG : cost ≤ gas
    · simp only [hG, ↓reduceIte, Option.map_some, List.cons_append, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp
    · simp [hG]

private theorem list_set_append_left {α : Type} :
    ∀ (xs ys : List α) (idx : Nat) (v : α),
      idx < xs.length → (xs ++ ys).set idx v = xs.set idx v ++ ys
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: tl, ys, 0, v, _ => rfl
  | x :: tl, ys, i + 1, v, h => by
    simp only [List.cons_append, List.set_cons_succ]
    rw [list_set_append_left tl ys i v (by simp at h; omega)]

theorem swapStackTop_append_stack {k : Nat} {stk below : List Word}
    (hReq : k + 1 ≤ stk.length) :
    swapStackTop k (stk ++ below) = (swapStackTop k stk).map (· ++ below) ∧
    ∀ s', swapStackTop k stk = some s' → s'.length = stk.length := by
  cases stk with
  | nil => simp at hReq
  | cons top rest =>
    simp only [List.length_cons] at hReq
    unfold swapStackTop
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk0b : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
      simp only [hk0b, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      have hLt : k - 1 < rest.length := by omega
      have hGet1 : rest[k - 1]? = some rest[k - 1] := List.getElem?_eq_getElem hLt
      have hGet2 : (rest ++ below)[k - 1]? = some rest[k - 1] := by
        rw [List.getElem?_append_left hLt, hGet1]
      have hSetApp : (rest ++ below).set (k - 1) top = rest.set (k - 1) top ++ below :=
        list_set_append_left rest below (k - 1) top hLt
      rw [hGet1, hGet2, hSetApp]
      refine ⟨rfl, ?_⟩
      intro s' hs; injection hs with hEq; subst hEq; simp

private theorem execMessageCall_append_stack {subExec : Option SubCallFn} {isStaticCall : Bool}
    {g1 g2 g3 g4 g5 g6 g7 : Word} {r below : List Word} {stk1 stk2 : List Word}
    {env : CallEnv} {w : WorldState} {mem : ByteArray} {aw gas : Nat} {rd : ByteArray} :
    execMessageCall subExec isStaticCall g1 g2 g3 g4 g5 g6 g7 (r ++ below) env w
        { stack := stk1, mem := mem, activeWords := aw, gas := gas, returndata := rd } =
      (execMessageCall subExec isStaticCall g1 g2 g3 g4 g5 g6 g7 r env w
        { stack := stk2, mem := mem, activeWords := aw, gas := gas, returndata := rd }).map
        (fun (w', cs') => (w', { cs' with stack := cs'.stack ++ below })) ∧
    (∀ w' cs',
      execMessageCall subExec isStaticCall g1 g2 g3 g4 g5 g6 g7 r env w
        { stack := stk2, mem := mem, activeWords := aw, gas := gas, returndata := rd } = some (w', cs') →
      cs'.stack.length = r.length + 1) := by
  unfold execMessageCall; dsimp only
  by_cases hTrap : ((!isStaticCall && (g3 != 0#256)) && env.isStatic) = true
  · simp only [hTrap, ↓reduceIte]; exact ⟨rfl, fun _ _ h => by cases h⟩
  simp only [hTrap, Bool.false_eq_true, ↓reduceIte]
  by_cases hG : gas < 100 + (if (!isStaticCall && (g3 != 0#256)) = true then 9000 else 0) +
      (expandMem2 aw g4.toNat g5.toNat g6.toNat g7.toNat).2
  · simp only [hG, ↓reduceIte]; exact ⟨rfl, fun _ _ h => by cases h⟩
  simp only [hG, ↓reduceIte]
  split
  · split <;> (
      simp only [Option.map_some, List.cons_append, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp)
  · simp only [Option.map_some, List.cons_append, Option.some.injEq, Prod.mk.injEq, true_and]
    intro w' cs' ⟨_, hc⟩; subst hc; simp

theorem execCoreOpcode_append_stack {subExec : Option SubCallFn} {op : UInt8}
    {pops pushes reqDepth : Nat}
    (hSpec : coreOpStackSpec op = some (pops, pushes, reqDepth))
    {env : CallEnv} {w : WorldState} {cs : CoreState} {below : List Word}
    (hDepth : reqDepth ≤ cs.stack.length)
    (hPops : pops ≤ cs.stack.length)
    (hBelow : below.length ≤ maxStackDepth) :
    execCoreOpcode subExec maxStackDepth op env w { cs with stack := cs.stack ++ below } =
      (execCoreOpcode subExec (maxStackDepth - below.length) op env w cs).map
        (fun (w', cs') => (w', { cs' with stack := cs'.stack ++ below })) ∧
    (∀ w' cs',
      execCoreOpcode subExec (maxStackDepth - below.length) op env w cs = some (w', cs') →
      cs'.stack.length = cs.stack.length - pops + pushes) := by
  unfold coreOpStackSpec at hSpec
  unfold execCoreOpcode
  by_cases hDup : (0x80 ≤ op && op ≤ 0x8f) = true
  · simp only [hDup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hSpec ⊢
    obtain ⟨rfl, rfl, rfl⟩ := hSpec
    have hLt : (op - 0x80).toNat < cs.stack.length := by omega
    have hGet1 : cs.stack[(op - 0x80).toNat]? = some cs.stack[(op - 0x80).toNat] := List.getElem?_eq_getElem hLt
    have hGet2 : (cs.stack ++ below)[(op - 0x80).toNat]? = some cs.stack[(op - 0x80).toNat] := by
      rw [List.getElem?_append_left hLt, hGet1]
    rw [hGet1, hGet2]; dsimp only
    rw [pushWordCap_append_stack hBelow, Option.map_map]
    cases hp : pushWordCap (maxStackDepth - below.length) cs.stack[(op - 0x80).toNat] 3 cs with
    | none => simp
    | some c1 =>
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc
      unfold pushWordCap at hp
      by_cases hOk : (3 ≤ cs.gas && cs.stack.length < maxStackDepth - below.length) = true
      · simp only [hOk, ↓reduceIte, Option.some.injEq] at hp; subst hp; simp
      · simp [hOk] at hp
  simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  by_cases hSwap : (0x90 ≤ op && op ≤ 0x9f) = true
  · simp only [hSwap, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hSpec ⊢
    obtain ⟨rfl, rfl, rfl⟩ := hSpec
    rcases cs with ⟨stk, mem, aw, gas, rd⟩
    dsimp only at hDepth ⊢
    have ⟨hSwEq, hSwLen⟩ := swapStackTop_append_stack (below := below) hDepth
    by_cases hG : 3 ≤ gas
    · simp only [hG, ↓reduceIte, hSwEq, Option.map_map]
      cases hs : swapStackTop (op - 0x8f).toNat stk with
      | none => simp
      | some s1 =>
        simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Prod.mk.injEq, true_and]
        intro w' cs' ⟨_, hc⟩; subst hc; dsimp only; rw [hSwLen s1 hs]; omega
    · simp [hG]
  simp only [hSwap, Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  by_cases hLog : (0xa0 ≤ op && op ≤ 0xa4) = true
  · simp only [hLog, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hSpec ⊢
    obtain ⟨rfl, rfl, rfl⟩ := hSpec
    by_cases hSt : env.isStatic = true; · simp [hSt]
    simp only [hSt, Bool.false_eq_true, ↓reduceIte]
    rcases cs with ⟨stk, mem, aw, gas, rd⟩
    dsimp only at hPops ⊢
    rcases stk with _ | ⟨a, _ | ⟨b, r⟩⟩
    · dsimp at hPops; omega
    · dsimp at hPops; omega
    · simp only [List.length_cons] at hPops
      have hrLen : (op - 0xa0).toNat ≤ r.length := by omega
      have hNotLt1 : ¬ (r.length < (op - 0xa0).toNat) := by omega
      have hNotLt2 : ¬ ((r ++ below).length < (op - 0xa0).toNat) := by simp; omega
      have hTake : (r ++ below).take (op - 0xa0).toNat = r.take (op - 0xa0).toNat :=
        List.take_append_of_le_length hrLen
      have hDrop : (r ++ below).drop (op - 0xa0).toNat = r.drop (op - 0xa0).toNat ++ below :=
        List.drop_append_of_le_length hrLen
      simp only [List.cons_append, hNotLt1, hNotLt2, ↓reduceIte, hTake, hDrop]
      by_cases hCost : gas < 375 + 375 * (op - 0xa0).toNat + 8 * b.toNat + (expandMem1 aw a.toNat b.toNat).2
      · simp [hCost]
      · simp only [hCost, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
        intro w' cs' ⟨_, hc⟩; subst hc; simp only [List.length_drop, List.length_cons]; omega
  simp only [hLog, Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  -- Single split on `op.toNat` in goal, rewriting into `hSpec`!
  generalize hCode : op.toNat = codeN at hSpec ⊢
  clear hCode hDup hSwap hLog op
  split
  all_goals try (
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec
    obtain ⟨rfl, rfl, rfl⟩ := hSpec
    exact binPureOp_append_stack hPops)
  all_goals try (
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec
    obtain ⟨rfl, rfl, rfl⟩ := hSpec
    exact unPureOp_append_stack hPops)
  all_goals try (
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec
    obtain ⟨rfl, rfl, rfl⟩ := hSpec
    exact pushWordCap_map_pair_append_stack hBelow)
  -- Remaining explicit memory/storage/call/default arms:
  · -- 0x20 KECCAK256
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    rcases cs with ⟨_ | ⟨offW, _ | ⟨szW, r⟩⟩, mem, aw, gas, rd⟩ <;>
      try (dsimp at hPops; omega; done)
    dsimp only [List.cons_append]
    by_cases hG : 30 + 6 * ceilWords szW.toNat + (expandMem1 aw offW.toNat szW.toNat).2 ≤ gas
    · simp only [hG, ↓reduceIte, Option.map_some, List.cons_append, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp
    · simp [hG]
  · -- 0x37 CALLDATACOPY
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    rcases cs with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩, mem, aw, gas, rd⟩ <;>
      try (dsimp at hPops; omega; done)
    dsimp only [List.cons_append]
    by_cases hG : 3 + 3 * ceilWords c.toNat + (expandMem1 aw a.toNat c.toNat).2 ≤ gas
    · simp only [hG, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp
    · simp [hG]
  · -- 0x3e RETURNDATACOPY
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    rcases cs with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩, mem, aw, gas, rd⟩ <;>
      try (dsimp at hPops; omega; done)
    dsimp only [List.cons_append]
    by_cases hOob : rd.size < b.toNat + c.toNat; · simp [hOob]
    simp only [hOob, ↓reduceIte]
    by_cases hG : 3 + 3 * ceilWords c.toNat + (expandMem1 aw a.toNat c.toNat).2 ≤ gas
    · simp only [hG, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp
    · simp [hG]
  · -- 0x50 POP
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    rcases cs with ⟨_ | ⟨a, r⟩, mem, aw, gas, rd⟩ <;>
      try (dsimp at hPops; omega; done)
    dsimp only [List.cons_append]
    by_cases hG : 2 ≤ gas
    · simp only [hG, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp
    · simp [hG]
  · -- 0x51 MLOAD
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    rcases cs with ⟨_ | ⟨offW, r⟩, mem, aw, gas, rd⟩ <;>
      try (dsimp at hPops; omega; done)
    dsimp only [List.cons_append]
    by_cases hG : 3 + (expandMem1 aw offW.toNat 32).2 ≤ gas
    · simp only [hG, ↓reduceIte, Option.map_some, List.cons_append, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp
    · simp [hG]
  · -- 0x52 MSTORE
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    rcases cs with ⟨_ | ⟨a, _ | ⟨b, r⟩⟩, mem, aw, gas, rd⟩ <;>
      try (dsimp at hPops; omega; done)
    dsimp only [List.cons_append]
    by_cases hG : 3 + (expandMem1 aw a.toNat 32).2 ≤ gas
    · simp only [hG, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp
    · simp [hG]
  · -- 0x53 MSTORE8
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    rcases cs with ⟨_ | ⟨a, _ | ⟨b, r⟩⟩, mem, aw, gas, rd⟩ <;>
      try (dsimp at hPops; omega; done)
    dsimp only [List.cons_append]
    by_cases hG : 3 + (expandMem1 aw a.toNat 1).2 ≤ gas
    · simp only [hG, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp
    · simp [hG]
  · -- 0x55 SSTORE
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    by_cases hSt : env.isStatic = true; · simp [hSt]
    simp only [hSt, Bool.false_eq_true, ↓reduceIte]
    rcases cs with ⟨_ | ⟨a, _ | ⟨b, r⟩⟩, mem, aw, gas, rd⟩ <;>
      try (dsimp at hPops; omega; done)
    dsimp only [List.cons_append]
    let scost := if w.storage env.self a == b then 100 else if w.storage env.self a == 0#256 then 20000 else 2900
    by_cases hG : scost ≤ gas
    · simp only [scost, hG, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp
    · simp only [scost, hG, ↓reduceIte]; exact ⟨rfl, fun _ _ h => by cases h⟩
  · -- 0x5a GAS
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    rcases cs with ⟨stk, mem, aw, gas, rd⟩; dsimp only
    rw [List.length_append]
    have hEquiv : (stk.length + below.length < maxStackDepth) ↔ (stk.length < maxStackDepth - below.length) := by omega
    by_cases hG : 2 ≤ gas
    · by_cases hS : stk.length < maxStackDepth - below.length
      · have hS' : stk.length + below.length < maxStackDepth := hEquiv.mpr hS
        simp only [hG, hS, hS', decide_true, Bool.and_self, ↓reduceIte, List.cons_append,
          Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
        intro w' cs' ⟨_, hc⟩; subst hc; simp
      · have hS' : ¬ (stk.length + below.length < maxStackDepth) := fun hc => hS (hEquiv.mp hc)
        simp [hG, hS, hS']
    · simp [hG]
  · -- 0x5d TSTORE
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    by_cases hSt : env.isStatic = true; · simp [hSt]
    simp only [hSt, Bool.false_eq_true, ↓reduceIte]
    rcases cs with ⟨_ | ⟨a, _ | ⟨b, r⟩⟩, mem, aw, gas, rd⟩ <;>
      try (dsimp at hPops; omega; done)
    dsimp only [List.cons_append]
    by_cases hG : 100 ≤ gas
    · simp only [hG, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp
    · simp [hG]
  · -- 0x5e MCOPY
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    rcases cs with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩, mem, aw, gas, rd⟩ <;>
      try (dsimp at hPops; omega; done)
    dsimp only [List.cons_append]
    by_cases hG : 3 + 3 * ceilWords c.toNat + (expandMem2 aw a.toNat c.toNat b.toNat c.toNat).2 ≤ gas
    · simp only [hG, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      intro w' cs' ⟨_, hc⟩; subst hc; simp
    · simp [hG]
  · -- 0xf1 CALL
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    rcases cs with ⟨_ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, _ | ⟨g7, r⟩⟩⟩⟩⟩⟩⟩, mem, aw, gas, rd⟩ <;>
      try (dsimp at hPops; omega; done)
    dsimp only [List.cons_append]
    have ⟨hEq, hLen⟩ := execMessageCall_append_stack (subExec := subExec) (isStaticCall := false)
      (g1 := g1) (g2 := g2) (g3 := g3) (g4 := g4) (g5 := g5) (g6 := g6) (g7 := g7)
      (r := r) (below := below)
      (stk1 := g1 :: g2 :: g3 :: g4 :: g5 :: g6 :: g7 :: (r ++ below))
      (stk2 := g1 :: g2 :: g3 :: g4 :: g5 :: g6 :: g7 :: r)
      (env := env) (w := w) (mem := mem) (aw := aw) (gas := gas) (rd := rd)
    refine ⟨hEq, fun w' cs' h => ?_⟩
    rw [hLen w' cs' h]; simp
  · -- 0xfa STATICCALL
    simp only [Option.some.injEq, Prod.mk.injEq] at hSpec; obtain ⟨rfl, rfl, rfl⟩ := hSpec
    rcases cs with ⟨_ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, r⟩⟩⟩⟩⟩⟩, mem, aw, gas, rd⟩ <;>
      try (dsimp at hPops; omega; done)
    dsimp only [List.cons_append]
    have ⟨hEq, hLen⟩ := execMessageCall_append_stack (subExec := subExec) (isStaticCall := true)
      (g1 := g1) (g2 := g2) (g3 := 0#256) (g4 := g3) (g5 := g4) (g6 := g5) (g7 := g6)
      (r := r) (below := below)
      (stk1 := g1 :: g2 :: g3 :: g4 :: g5 :: g6 :: (r ++ below))
      (stk2 := g1 :: g2 :: g3 :: g4 :: g5 :: g6 :: r)
      (env := env) (w := w) (mem := mem) (aw := aw) (gas := gas) (rd := rd)
    refine ⟨hEq, fun w' cs' h => ?_⟩
    rw [hLen w' cs' h]; simp
  · -- Unassigned opcode (`none` in `coreOpStackSpec`)
    split at hSpec <;> first | contradiction | cases hSpec

/-! ## 4. Gas Non-Increase (`evalStmt_gas_le`) & `evalWhileLoop_fuel_irrelevant` -/

theorem evalWhileLoop_gas_le {evalCond evalBody : WorldState → CoreState → StmtResult}
    (hCond : ∀ w0 c0 w1 c1, evalCond w0 c0 = .cont w1 c1 → c1.gas ≤ c0.gas)
    (hBody : ∀ w0 c0 w1 c1, evalBody w0 c0 = .cont w1 c1 → c1.gas ≤ c0.gas)
    (hidden : Nat) :
    ∀ (fuel : Nat) (w w' : WorldState) (cs cs' : CoreState),
      evalWhileLoop evalCond evalBody hidden fuel w cs = .cont w' cs' →
      cs'.gas ≤ cs.gas
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, w, w', cs, cs', h => by
    unfold evalWhileLoop at h
    by_cases hG1 : cs.gas < 1; · simp [hG1] at h
    simp only [hG1, ↓reduceIte] at h
    cases hc : evalCond w { cs with gas := cs.gas - 1 } with
    | halt _ => rw [hc] at h; cases h
    | cont wCond csCond =>
      rw [hc] at h; dsimp only at h
      have hLe1 := hCond _ _ _ _ hc
      rcases csCond with ⟨stkC, memC, awC, gasC, rdC⟩
      dsimp only at hLe1 h
      cases stkC with
      | nil => cases h
      | cons cond rest =>
        dsimp only at h
        by_cases hTrap : (gasC < 16 || !(1 + rest.length + hidden < maxStackDepth)) = true
        · simp only [hTrap, ↓reduceIte] at h; cases h
        simp only [hTrap, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hZero : (cond == 0#256) = true
        · simp only [hZero, ↓reduceIte] at h
          by_cases h17 : gasC < 17; · simp [h17] at h
          simp only [h17, ↓reduceIte, StmtResult.cont.injEq] at h
          rcases h with ⟨_, rfl⟩; dsimp only; omega
        · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at h
          cases hb : evalBody wCond { stack := rest, mem := memC, activeWords := awC, gas := gasC - 16, returndata := rdC } with
          | halt _ => rw [hb] at h; cases h
          | cont wAfter csAfter =>
            rw [hb] at h; dsimp only at h
            have hLe2 := hBody _ _ _ _ hb
            dsimp only at hLe2
            by_cases hBack : (csAfter.gas < 11 || !(csAfter.stack.length + hidden < maxStackDepth)) = true
            · simp only [hBack, ↓reduceIte] at h; cases h
            simp only [hBack, Bool.false_eq_true, ↓reduceIte] at h
            have hRec := evalWhileLoop_gas_le hCond hBody hidden fuel _ _ _ _ h
            dsimp only at hRec; omega

theorem evalWhileLoop_fuel_irrelevant {evalCond evalBody : WorldState → CoreState → StmtResult}
    (hCond : ∀ w0 c0 w1 c1, evalCond w0 c0 = .cont w1 c1 → c1.gas ≤ c0.gas)
    (hBody : ∀ w0 c0 w1 c1, evalBody w0 c0 = .cont w1 c1 → c1.gas ≤ c0.gas)
    (hidden : Nat) :
    ∀ (f1 f2 : Nat) (w : WorldState) (cs : CoreState),
      cs.gas < f1 → cs.gas < f2 →
      evalWhileLoop evalCond evalBody hidden f1 w cs = evalWhileLoop evalCond evalBody hidden f2 w cs
  | 0, _, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, w, cs, h1, h2 => by
    unfold evalWhileLoop
    by_cases hG1 : cs.gas < 1; · simp [hG1]
    simp only [hG1, ↓reduceIte]
    cases hc : evalCond w { cs with gas := cs.gas - 1 } with
    | halt _ => rfl
    | cont wCond csCond =>
      have hLe1 := hCond _ _ _ _ hc; dsimp only at hLe1 ⊢
      cases csCond.stack with
      | nil => rfl
      | cons cond rest =>
        dsimp only
        by_cases hTrap : (csCond.gas < 16 || !(1 + rest.length + hidden < maxStackDepth)) = true
        · simp [hTrap]
        simp only [hTrap, Bool.false_eq_true, ↓reduceIte]
        by_cases hZero : (cond == 0#256) = true
        · simp [hZero]
        simp only [hZero, Bool.false_eq_true, ↓reduceIte]
        cases hb : evalBody wCond { csCond with stack := rest, gas := csCond.gas - 16 } with
        | halt _ => rfl
        | cont wAfter csAfter =>
          have hLe2 := hBody _ _ _ _ hb; dsimp only at hLe2 ⊢
          by_cases hBack : (csAfter.gas < 11 || !(csAfter.stack.length + hidden < maxStackDepth)) = true
          · simp [hBack]
          simp only [hBack, Bool.false_eq_true, ↓reduceIte]
          exact evalWhileLoop_fuel_irrelevant hCond hBody hidden f1 f2 wAfter
            { csAfter with gas := csAfter.gas - 11 } (by dsimp only; omega) (by dsimp only; omega)

theorem evalStmt_gas_le (subExec : Option SubCallFn) (fns : Array EvmFn) (env : CallEnv) :
    ∀ (rank : Nat) (s : EvmStmt) (hidden : Nat) (w w' : WorldState) (cs cs' : CoreState),
      evalStmt subExec fns env rank s hidden w cs = .cont w' cs' →
      cs'.gas ≤ cs.gas := by
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ihRank =>
    intro s
    induction s with
    | skip =>
      intro hidden w w' cs cs' h
      unfold evalStmt at h; injection h with _ hc; subst hc; exact Nat.le_refl _
    | prim p =>
      intro hidden w w' cs cs' h
      unfold evalStmt evalPrimOp at h
      cases p with
      | coreOp op =>
        dsimp only at h
        by_cases hAllow : isAllowedCoreOp op = true
        · simp only [hAllow, ↓reduceIte] at h
          cases hc : execCoreOpcode subExec (maxStackDepth - hidden) op env w cs with
          | none => rw [hc] at h; cases h
          | some pair =>
            rw [hc] at h; obtain ⟨w1, c1⟩ := pair
            injection h with _ hCs; subst hCs
            exact Nat.le_of_lt (execCoreOpcode_props hc).1
        · simp [hAllow] at h
      | pushBytes bs =>
        dsimp only at h
        by_cases hLen : (1 ≤ bs.length && bs.length ≤ 32) = true
        · simp only [hLen, ↓reduceIte] at h
          cases hp : pushWordCap (maxStackDepth - hidden) (bytesToWordBE bs) 3 cs with
          | none => rw [hp] at h; cases h
          | some c1 =>
            rw [hp] at h; injection h with _ hCs; subst hCs
            exact Nat.le_of_lt (pushWordCap_gas_lt (by decide) hp)
        · simp [hLen] at h
    | halt _ =>
      intro _ _ _ _ _ h; unfold evalStmt at h; cases h
    | seq s1 s2 ih1 ih2 =>
      intro hidden w w' cs cs' h
      unfold evalStmt at h
      cases h1 : evalStmt subExec fns env rank s1 hidden w cs with
      | halt _ => rw [h1] at h; cases h
      | cont w1 c1 =>
        rw [h1] at h
        exact Nat.le_trans (ih2 hidden w1 w' c1 cs' h) (ih1 hidden w w1 cs c1 h1)
    | ifNz t e iht ihe =>
      intro hidden w w' cs cs' h
      rcases cs with ⟨stk, mem, aw, gas, rd⟩
      unfold evalStmt at h; dsimp only at h ⊢
      cases stk with
      | nil => cases h
      | cons cond rest =>
        dsimp only at h
        by_cases hTrap : (gas < 16 || !(1 + rest.length + hidden < maxStackDepth)) = true
        · simp only [hTrap, ↓reduceIte] at h; cases h
        simp only [hTrap, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hNz : (cond != 0#256) = true
        · simp only [hNz, ↓reduceIte] at h
          cases ht : evalStmt subExec fns env rank t hidden w { stack := rest, mem := mem, activeWords := aw, gas := gas - 16, returndata := rd } with
          | halt _ => rw [ht] at h; cases h
          | cont w1 c1 =>
            rw [ht] at h; dsimp only at h
            have hLe := iht hidden _ _ _ _ ht; dsimp only at hLe
            by_cases h12 : (c1.gas < 12 || !(c1.stack.length + hidden < maxStackDepth)) = true
            · simp only [h12, ↓reduceIte] at h; cases h
            simp only [h12, Bool.false_eq_true, ↓reduceIte, StmtResult.cont.injEq] at h
            rcases h with ⟨_, rfl⟩; dsimp only; omega
        · simp only [hNz, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h17 : gas < 17; · simp [h17] at h
          simp only [h17, ↓reduceIte] at h
          cases he : evalStmt subExec fns env rank e hidden w { stack := rest, mem := mem, activeWords := aw, gas := gas - 17, returndata := rd } with
          | halt _ => rw [he] at h; cases h
          | cont w1 c1 =>
            rw [he] at h; dsimp only at h
            have hLe := ihe hidden _ _ _ _ he; dsimp only at hLe
            by_cases h1 : c1.gas < 1; · simp [h1] at h
            simp only [h1, ↓reduceIte, StmtResult.cont.injEq] at h
            rcases h with ⟨_, rfl⟩; dsimp only; omega
    | whileNz c b ihc ihb =>
      intro hidden w w' cs cs' h
      unfold evalStmt at h
      exact evalWhileLoop_gas_le
        (fun w0 c0 w1 c1 => ihc hidden w0 w1 c0 c1)
        (fun w0 c0 w1 c1 => ihb hidden w0 w1 c0 c1)
        hidden (cs.gas + 1) w w' cs cs' h
    | callFn idx =>
      intro hidden w w' cs cs' h
      unfold evalStmt at h
      cases rank with
      | zero => dsimp only at h; cases h
      | succ r =>
        dsimp only at h
        by_cases hLt : idx < r + 1
        · simp only [hLt, ↓reduceIte] at h
          cases hFn : fns[idx]? with
          | none => rw [hFn] at h; cases h
          | some fn =>
            rw [hFn] at h; dsimp only at h
            by_cases h15 : (cs.gas < 15 || !(cs.stack.length + hidden + 1 < maxStackDepth)) = true
            · simp only [h15, ↓reduceIte] at h; cases h
            simp only [h15, Bool.false_eq_true, ↓reduceIte] at h
            cases hb : evalStmt subExec fns env idx fn.body (hidden + 1 + cs.stack.length) w
                { cs with stack := [], gas := cs.gas - 15 } with
            | halt _ => rw [hb] at h; cases h
            | cont wRet csRet =>
              rw [hb] at h; dsimp only at h
              have hLe := ihRank idx hLt fn.body _ _ _ _ _ hb; dsimp only at hLe
              by_cases h9 : csRet.gas < 9; · simp [h9] at h
              simp only [h9, ↓reduceIte, StmtResult.cont.injEq] at h
              rcases h with ⟨_, rfl⟩; dsimp only; omega
        · simp [hLt] at h

end Dreggference.Evm

#assert_std_axioms
  Dreggference.Evm.encodePush2_decode_word
  Dreggference.Evm.emitStmt_length
  Dreggference.Evm.emitStmt_wfCode
  Dreggference.Evm.execCoreOpcode_append_stack
  Dreggference.Evm.evalWhileLoop_fuel_irrelevant
  Dreggference.Evm.evalStmt_gas_le
