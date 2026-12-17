-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3OrdinaryFetch
import Dreggference.Evm.P3ExitKernel

/-!
# The EVM runs ExitP's extra kernel

`P3ExitRegular.extra plan` is the tail of the ExitP round evaluator `privateProfile plan`. It
copies the 119 kernel inputs into a register bank at `0x4000` (zero, one, the 41 points, the
offset weights 25 to 28 of `ul` and `vl`, the 64 rotation correlations, and registers 115 to 118
that the round evaluator saved), writes the operation stream at `0x8000` (eight 32-bit codes a word:
the product bit, then the byte addresses of the two operand registers), runs it, writing
operation `k` to register `119 + k`, and returns two words: the round evaluator's constant and
matrix, each XORed with a result register.

`extra_spec` states it for every `plan` that `Fits` (operands below the operation's register,
products marked by 1, at most 512 registers, result registers among them): from memory where the
inputs sit as `KIn` says, `extra plan` returns `word (val F off ^^^ rep (den 119 (opsOf plan) inp
plan.offset)) ++ word (val F t2 ^^^ rep (den 119 (opsOf plan) inp plan.linearAt))`, or halts
exceptionally. `kernel_fits` discharges `Fits` for `P3ExitTape.kernel` from `kernelTight`, which
the build evaluates (`#assert_pinned_exit`), and `kernel_spec` composes with
`P3ExitTape.kernel_at_point`.
-/

namespace Dreggference.Evm.P3ExitExtra
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3OrdinaryProg (Returns returns_haltOk returns_error line_return rd_two_words
  pstep_mstore put_run)
open Dreggference.Evm.ViewCall (HaltOk rd upd Keep read_rd mb_write' mem_ok)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length toNat_word rd_upd_word scratch scratch_frame
  productNat_lt times_rep fns_zero rd_upd_apart)
set_option autoImplicit false

/-! ## Memory copies -/

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop}

/-- `MCOPY` copies `n` bytes from `s` to `d` and keeps the world. -/
theorem line_mcopy (hR : HaltOk R) {w : World} {F : Nat → UInt8} (d s n : Nat) (r : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (d :: s :: n :: r)) (Line w (upd F d (rd F s n)) r) R
      (.prim (.coreOp 0x5e)) :=
  hoare_plainH hR (op := .mcopy) (by decide) fun s0 hs s' hst => by
    obtain ⟨x, y, z, rest, hl, hx, hy, hz, hr⟩ := map_cons3 hs.2.2
    obtain ⟨m', hm, rfl⟩ := mem_ok rfl hst
    obtain ⟨_, ⟨a, b, c⟩, rest', pushed, hstk, _, happ, hout, _, _⟩ := MemoryRow.step_ok hm
    have e : x :: y :: z :: (rest ++ List.replicate hidden 0) =
        (a : U256) :: (b : U256) :: (c : U256) :: rest' := by
      rw [← List.cons_append, ← List.cons_append, ← List.cons_append, ← hl]; exact hstk
    injection e with e1 e2
    injection e2 with e2 e3
    injection e3 with e3 e4
    subst e1; subst e2; subst e3; subst e4
    simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
    obtain ⟨hmem, hp⟩ := happ
    subst hp
    refine ⟨hs.1, ?_, ?_⟩
    · show mb m'.memory = _
      have e : ∀ (m : Memory) (i n : Nat), (m.read i n).2 = m.extend i n := fun _ _ _ => rfl
      rw [← hmem, mb_write', e, Dreggference.Evm.mb_extend, read_rd,
        show mb (padHiddenStack hidden s0).machine.memory = F from hs.2.1, hx, hy, hz]
    · rw [strip_stack hidden _ rest (by show m'.stack = _; rw [hout]; rfl), hr]

theorem rd_shift {F G : Nat → UInt8} {a b n : Nat} (h : ∀ k, k < n → G (a + k) = F (b + k)) :
    rd G a n = rd F b n :=
  List.map_congr_left fun k hk => h k (List.mem_range.mp hk)

/-- A word inside a copied range. -/
theorem val_copy (F : Nat → UInt8) (d s n j : Nat) (hj : 32 * j + 32 ≤ n) :
    val (upd F d (rd F s n)) (d + 32 * j) = val F (s + 32 * j) := by
  unfold val
  congr 1
  refine rd_shift fun k hk => ?_
  simp only [upd, rd_length]
  rw [if_pos (by omega), List.getD_eq_getElem?_getD, show d + 32 * j + k - d = 32 * j + k by omega]
  simp [rd, List.getElem?_map, List.getElem?_range (show 32 * j + k < n by omega), Nat.add_assoc]

/-! ## The operation stream -/

/-- The 32-bit code of an operation: the product bit, the operand registers' byte addresses. -/
def code (o : Nat × Nat × Nat) : Nat :=
  (o.1 <<< 31) + ((0x4000 + 32 * o.2.1) <<< 16) + (0x4000 + 32 * o.2.2)

/-- Word `k` of the stream: the codes of operations `8 k` to `8 k + 7`, the first highest. -/
def wordOf (ops : List (Nat × Nat × Nat)) (k : Nat) : Nat :=
  (List.range 8).foldl (fun z i =>
    match ops[8 * k + i]? with
    | none => z <<< 32
    | some (op, l, r) => (z <<< 32) + (op <<< 31) + ((0x4000 + 32 * l) <<< 16) + (0x4000 + 32 * r)) 0

/-- Slot `i` of a stream word. -/
def slot (ops : List (Nat × Nat × Nat)) (k i : Nat) : Nat :=
  match ops[8 * k + i]? with
  | none => 0
  | some o => code o

theorem wordOf_eq (ops : List (Nat × Nat × Nat)) (k : Nat) :
    wordOf ops k = (List.range 8).foldl (fun z i => z * 2 ^ 32 + slot ops k i) 0 := by
  unfold wordOf
  congr 1
  funext z i
  unfold slot code
  cases ops[8 * k + i]? with
  | none => simp only [Nat.shiftLeft_eq, Nat.add_zero]
  | some o => obtain ⟨op, l, r⟩ := o; simp only [Nat.shiftLeft_eq]; omega

/-- Base-`2^32` digits. -/
theorem fold_digits (g : Nat → Nat) (hg : ∀ i, g i < 2 ^ 32) : ∀ n : Nat,
    (List.range n).foldl (fun z i => z * 2 ^ 32 + g i) 0 < 2 ^ (32 * n) ∧
      ∀ i, i < n → (List.range n).foldl (fun z i => z * 2 ^ 32 + g i) 0 / 2 ^ (32 * (n - 1 - i))
        % 2 ^ 32 = g i
  | 0 => ⟨by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨hlt, hd⟩ := fold_digits g hg n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (fun z i => z * 2 ^ 32 + g i) 0 = W at hlt hd
    have hgn := hg n
    refine ⟨?_, fun i hi => ?_⟩
    · rw [Nat.mul_add, Nat.pow_add, Nat.mul_one]
      have : W * 2 ^ 32 + g n < (W + 1) * 2 ^ 32 := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right _ hlt)
    · by_cases e : i = n
      · subst e
        rw [show 32 * (i + 1 - 1 - i) = 0 by omega, Nat.pow_zero, Nat.div_one,
          Nat.mul_add_mod_of_lt hgn]
      · have hin : i < n := by omega
        rw [show 32 * (n + 1 - 1 - i) = 32 * (n - 1 - i) + 32 by omega, Nat.pow_add, Nat.mul_comm (2 ^ _),
          ← Nat.div_div_eq_div_mul, Nat.mul_comm W, Nat.mul_add_div (Nat.two_pow_pos 32),
          Nat.div_eq_of_lt hgn, Nat.add_zero]
        exact hd i hin

theorem code_lt (o : Nat × Nat × Nat) (h1 : o.1 ≤ 1) (hl : o.2.1 < 512) (hr : o.2.2 < 512) :
    code o < 2 ^ 32 := by
  obtain ⟨op, l, r⟩ := o
  simp only [code, Nat.shiftLeft_eq] at *
  have : op * 2 ^ 31 ≤ 2 ^ 31 := by
    calc op * 2 ^ 31 ≤ 1 * 2 ^ 31 := Nat.mul_le_mul_right _ h1
      _ = 2 ^ 31 := Nat.one_mul _
  omega

theorem slot_lt {ops : List (Nat × Nat × Nat)}
    (hops : ∀ o ∈ ops, o.1 ≤ 1 ∧ o.2.1 < 512 ∧ o.2.2 < 512) (k i : Nat) : slot ops k i < 2 ^ 32 := by
  unfold slot
  split
  · decide
  · rename_i o ho
    have h := hops o (List.mem_of_getElem? ho)
    exact code_lt o h.1 h.2.1 h.2.2

theorem wordOf_lt {ops : List (Nat × Nat × Nat)}
    (hops : ∀ o ∈ ops, o.1 ≤ 1 ∧ o.2.1 < 512 ∧ o.2.2 < 512) (k : Nat) : wordOf ops k < 2 ^ 256 := by
  rw [wordOf_eq]; exact (fold_digits _ (slot_lt hops k) 8).1

theorem wordOf_slot {ops : List (Nat × Nat × Nat)}
    (hops : ∀ o ∈ ops, o.1 ≤ 1 ∧ o.2.1 < 512 ∧ o.2.2 < 512) (k i : Nat) (hi : i < 8) :
    wordOf ops k / 2 ^ (32 * (7 - i)) % 2 ^ 32 = slot ops k i := by
  rw [wordOf_eq]; exact (fold_digits _ (slot_lt hops k) 8).2 i hi

/-- The four bytes at `a + 4 i` of a word at `a` are its slot `i`. -/
theorem rd4 (G : Nat → UInt8) (a i : Nat) (hi : i < 8) :
    Bytes.toNat (rd G (a + 4 * i) 4) = val G a / 2 ^ (32 * (7 - i)) % 2 ^ 32 := by
  have hs : rd G a 32 = rd G a (4 * i) ++ (rd G (a + 4 * i) 4 ++ rd G (a + 4 * i + 4) (28 - 4 * i)) := by
    rw [← rd_split, ← rd_split]; congr 1; omega
  unfold val
  rw [hs, toNat_append, toNat_append, List.length_append, rd_length, rd_length]
  have hM := Bytes.toNat_lt (rd G (a + 4 * i) 4)
  have hY := Bytes.toNat_lt (rd G (a + 4 * i + 4) (28 - 4 * i))
  rw [rd_length] at hM hY
  have e1 : (256 : Nat) ^ (28 - 4 * i) = 2 ^ (32 * (7 - i)) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; congr 1; omega
  have e2 : (256 : Nat) ^ (4 + (28 - 4 * i)) = 2 ^ 32 * 2 ^ (32 * (7 - i)) := by
    rw [Nat.pow_add, e1]
  rw [e1] at hY
  rw [e2, e1]
  rw [show (256 : Nat) ^ 4 = 2 ^ 32 from rfl] at hM
  generalize Bytes.toNat (rd G a (4 * i)) = X
  generalize Bytes.toNat (rd G (a + 4 * i) 4) = M at hM ⊢
  generalize Bytes.toNat (rd G (a + 4 * i + 4) (28 - 4 * i)) = Y at hY ⊢
  generalize (2 : Nat) ^ (32 * (7 - i)) = P at hY ⊢
  have hP : 0 < P := by omega
  rw [show X * (2 ^ 32 * P) + (M * P + Y) = Y + (X * 2 ^ 32 + M) * P by
      rw [Nat.add_mul, ← Nat.mul_assoc]; omega,
    Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hY, Nat.zero_add, Nat.mul_add_mod_of_lt hM]

/-- The word an `MLOAD` at an operation reads: its code on top. -/
theorem val_code (G : Nat → UInt8) (p : Nat) :
    ∃ r, r < 2 ^ 224 ∧ val G p = Bytes.toNat (rd G p 4) * 2 ^ 224 + r := by
  refine ⟨Bytes.toNat (rd G (p + 4) 28), ?_, ?_⟩
  · have := Bytes.toNat_lt (rd G (p + 4) 28); rwa [rd_length] at this
  · rw [val, show (32 : Nat) = 4 + 28 from rfl, rd_split, toNat_append, rd_length]

/-- What the loop extracts from a code. -/
theorem decode_code {v : Nat} {op l r : Nat} (hl : l < 512) (hr : r < 512) {x : Nat}
    (hx : x < 2 ^ 224) (hv : v = code (op, l, r) * 2 ^ 224 + x) :
    v >>> 255 = op ∧ (v >>> 240) &&& 32767 = 0x4000 + 32 * l ∧ (v >>> 224) &&& 65535 = 0x4000 + 32 * r := by
  subst hv
  have e : code (op, l, r) = op * 2147483648 + (0x4000 + 32 * l) * 65536 + (0x4000 + 32 * r) := by
    simp only [code, Nat.shiftLeft_eq, Nat.reducePow]
  rw [show 255 = 224 + 31 from rfl, show 240 = 224 + 16 from rfl, shift_top hx, shift_top hx,
    show 224 = 224 + 0 from rfl, shift_top hx, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, show (32767 : Nat) = 2 ^ 15 - 1 from rfl,
    show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod, e]
  simp only [Nat.reducePow]
  omega

/-! ## The program -/

open EvmDsl in
/-- The operand loads and the stream word of the loop. -/
def pairS : EvmStmt := eMload (eMload (pushNat 0xc00))
open EvmDsl in
def xS : EvmStmt := eMload (eAnd (eShr pairS (pushNat 240)) (pushNat 32767))
open EvmDsl in
def yS : EvmStmt := eMload (eAnd (eShr pairS (pushNat 224)) (pushNat 65535))
open EvmDsl in
def incS (a d : Nat) : EvmStmt := mstore (pushNat a) (eAdd (eMload (pushNat a)) (pushNat d))
open EvmDsl in
def bodyS : EvmStmt := seqList [
  .seq (eShr pairS (pushNat 255))
    (.ifNz (mstore (eMload (pushNat 0xc20)) (P3Wide.times xS yS))
      (mstore (eMload (pushNat 0xc20)) (eXor xS yS))),
  incS 0xc00 4, incS 0xc20 32]

open EvmDsl in
/-- `P3ExitRegular.extra plan`, spelled out. -/
def extraTerm (plan : P3ExitRegular.Sparse) : EvmStmt := seqList [
  mstore (pushNat 0x4000) (pushNat 0), mstore (pushNat 0x4020) (pushNat 1),
  mcopy (pushNat 0x4040) (pushNat 0x400) (pushNat 1312),
  mcopy (pushNat 0x4560) (pushNat 0x1320) (pushNat 128),
  mcopy (pushNat 0x45e0) (pushNat 0x1720) (pushNat 128),
  mcopy (pushNat 0x4660) (pushNat 0x2200) (pushNat 2048),
  seqList ((List.range ((plan.ops.length + 7) / 8)).map fun k =>
    mstore (pushNat (0x8000 + 32 * k)) (pushNat (wordOf plan.ops k))),
  mstore (pushNat 0xc00) (pushNat 0x8000), mstore (pushNat 0xc20) (pushNat 0x4ee0),
  .whileNz (eLt (eMload (pushNat 0xc00)) (pushNat (0x8000 + 4 * plan.ops.length))) bodyS,
  returnWords [eXor (eMload (pushNat 0xa80)) (eMload (pushNat (0x4000 + 32 * plan.offset))),
    eXor (eMload (pushNat 0xc40)) (eMload (pushNat (0x4000 + 32 * plan.linearAt)))]]

theorem extra_eq (plan : P3ExitRegular.Sparse) : P3ExitRegular.extra plan = extraTerm plan := rfl

/-! ## Memory facts -/

theorem val_upd_far (F : Nat → UInt8) {a b : Nat} (bs : List UInt8)
    (h : b + 32 ≤ a ∨ a + bs.length ≤ b) : val (upd F a bs) b = val F b := by
  unfold val; rw [rd_upd_apart _ _ _ _ _ h]

/-- Bytes below `0x4000` are those of `F`. -/
def Low (F G : Nat → UInt8) : Prop := ∀ k, k < 0x4000 → G k = F k

theorem Low.upd {F G : Nat → UInt8} (h : Low F G) {a : Nat} (bs : List UInt8) (ha : 0x4000 ≤ a) :
    Low F (upd G a bs) := fun k hk => (upd_apart G a bs (by omega)).trans (h k hk)

theorem Low.rd {F G : Nat → UInt8} (h : Low F G) {s n : Nat} (hs : s + n ≤ 0x4000) :
    rd G s n = rd F s n := rd_congr fun k _ hk => h k (by omega)

theorem Low.val {F G : Nat → UInt8} (h : Low F G) {a : Nat} (ha : a + 32 ≤ 0x4000) :
    val G a = val F a := val_congr fun k _ hk => h k (by omega)

/-! ## What the round evaluator leaves -/

open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_add)
open Dsig.Piop CommRingOps
open Dreggference.Evm.P3OrdinaryTape (den opVal Inputs)
open Dreggference.Evm.P3OrdinaryFront (rep_zero rep_one)

/-- Where `extra` reads the kernel inputs from: the 41 points at `0x400`, the offset weights 25
to 28 of `ul` (`0x1000`) and `vl` (`0x1400`), the 64 rotation correlations at `corr` (`0x2200`),
and bank registers 115 to 118, each the packed word of input `n`. -/
structure KIn (G : Nat → UInt8) (inp : Nat → F) : Prop where
  points : ∀ i, i < 41 → val G (0x400 + 32 * i) = rep (inp (2 + i))
  lanesU : ∀ i, i < 4 → val G (0x1320 + 32 * i) = rep (inp (43 + i))
  lanesV : ∀ i, i < 4 → val G (0x1720 + 32 * i) = rep (inp (47 + i))
  corr : ∀ i, i < 64 → val G (0x2200 + 32 * i) = rep (inp (51 + i))
  saved : ∀ i, i < 4 → val G (0x4000 + 32 * (115 + i)) = rep (inp (115 + i))

/-- The operations of a plan as a `den` list (opcode 1 a product). -/
def opsOf (plan : P3ExitRegular.Sparse) : Array (Bool × Nat × Nat) :=
  (plan.ops.map fun o => (o.1 == 1, o.2)).toArray

/-- What the loop needs of a plan; `kernel_fits` gives it for `P3ExitTape.kernel`. -/
structure Fits (plan : P3ExitRegular.Sparse) : Prop where
  ops : ∀ k o, plan.ops[k]? = some o → o.1 ≤ 1 ∧ o.2.1 < 119 + k ∧ o.2.2 < 119 + k
  room : 119 + plan.ops.length ≤ 512
  offset : plan.offset < 119 + plan.ops.length
  linear : plan.linearAt < 119 + plan.ops.length

theorem Fits.bound {plan : P3ExitRegular.Sparse} (h : Fits plan) :
    ∀ o ∈ plan.ops, o.1 ≤ 1 ∧ o.2.1 < 512 ∧ o.2.2 < 512 := by
  intro o ho
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem ho
  have h1 := h.ops k o (by rw [List.getElem?_eq_getElem hk, e])
  have h2 := h.room
  exact ⟨h1.1, by omega, by omega⟩

/-! ## Straight-line pieces -/

theorem prun_seqList (cd : Bytes) : ∀ (L : List EvmStmt) (σ : PS),
    prun cd (EvmDsl.seqList L) σ = L.foldl (fun acc s => acc.bind (prun cd s)) (some σ)
  | [], σ => rfl
  | [s], σ => rfl
  | s :: t :: rest, σ => by
    show (prun cd s σ).bind (prun cd (EvmDsl.seqList (t :: rest))) = _
    rw [List.foldl_cons, Option.bind_some]
    cases prun cd s σ with
    | none =>
      show none = _
      induction (t :: rest) with
      | nil => rfl
      | cons x xs ih => exact ih
    | some σ' => exact prun_seqList cd (t :: rest) σ'

/-- The stream words, written in order. -/
def streamMem (G : Nat → UInt8) (f : Nat → Nat) (n : Nat) : Nat → UInt8 :=
  (List.range n).foldl (fun H k => upd H ((0x8000 + 32 * k) % 2 ^ 256) (word (f k % 2 ^ 256))) G

theorem fold_some (cd : Bytes) (f : Nat → Nat) (st : List Nat) : ∀ (L : List Nat) (G : Nat → UInt8),
    (L.map fun k => EvmDsl.mstore (EvmDsl.pushNat (0x8000 + 32 * k)) (EvmDsl.pushNat (f k))).foldl
      (fun acc s => acc.bind (prun cd s)) (some (G, st)) =
    some (L.foldl (fun H k => upd H ((0x8000 + 32 * k) % 2 ^ 256) (word (f k % 2 ^ 256))) G, st)
  | [], G => rfl
  | k :: L, G => by
    rw [List.map_cons, List.foldl_cons, Option.bind_some, put_run, List.foldl_cons]
    exact fold_some cd f st L _

theorem stream_run (cd : Bytes) (f : Nat → Nat) (n : Nat) (G : Nat → UInt8) (st : List Nat) :
    prun cd (EvmDsl.seqList ((List.range n).map fun k =>
      EvmDsl.mstore (EvmDsl.pushNat (0x8000 + 32 * k)) (EvmDsl.pushNat (f k)))) (G, st) =
      some (streamMem G f n, st) := by
  rw [prun_seqList, fold_some]; rfl

theorem stream_low (G : Nat → UInt8) (f : Nat → Nat) : ∀ n, n ≤ 64 → ∀ k, k < 0x8000 →
    streamMem G f n k = G k
  | 0, _, k, _ => rfl
  | n + 1, hn, k, hk => by
    unfold streamMem
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      upd_apart _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    exact stream_low G f n (by omega) k hk

theorem stream_val (G : Nat → UInt8) (f : Nat → Nat) : ∀ n, n ≤ 64 → ∀ k, k < n →
    val (streamMem G f n) (0x8000 + 32 * k) = f k % 2 ^ 256
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, hn, k, hk => by
    unfold streamMem
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Nat.mod_eq_of_lt (show 0x8000 + 32 * n < 2 ^ 256 by omega)]
    by_cases e : k = n
    · subst e; exact val_word _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))
    · rw [val_upd_apart _ _ (word_length _) (by omega)]
      exact stream_val G f n (by omega) k (by omega)

theorem copy_hoare (hR : HaltOk R) {w : World} {F : Nat → UInt8} (d s n : Nat) (hd : d < 2 ^ 256)
    (hs : s < 2 ^ 256) (hn : n < 2 ^ 256) :
    EvmHoare fns ctx rank hidden (Line w F []) (Line w (upd F d (rd F s n)) []) R
      (EvmDsl.mcopy (EvmDsl.pushNat d) (EvmDsl.pushNat s) (EvmDsl.pushNat n)) := by
  show EvmHoare _ _ _ _ _ _ _ (.seq (EvmDsl.pushNat n) (.seq (EvmDsl.pushNat s)
    (.seq (EvmDsl.pushNat d) (.prim (.coreOp 0x5e)))))
  refine hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata n F []))
    (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata s F _))
      (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata d F _)) ?_))
  rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hn]
  exact line_mcopy hR d s n []

theorem put_hoare (hR : HaltOk R) {w : World} {G : Nat → UInt8} (a v : Nat) (ha : a < 2 ^ 256)
    (hv : v < 2 ^ 256) :
    EvmHoare fns ctx rank hidden (Line w G []) (Line w (upd G a (word v)) []) R
      (EvmDsl.mstore (EvmDsl.pushNat a) (EvmDsl.pushNat v)) := by
  have h := put_run ctx.calldata a v G []
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hv] at h
  exact prun_sound hR _ h

/-! ## The bank of inputs -/

/-- The memory after the two constant registers and the four copies. -/
def bankMem (M : Nat → UInt8) : Nat → UInt8 :=
  let G1 := upd (upd M 0x4000 (word 0)) 0x4020 (word 1)
  let G2 := upd G1 0x4040 (rd G1 0x400 1312)
  let G3 := upd G2 0x4560 (rd G2 0x1320 128)
  let G4 := upd G3 0x45e0 (rd G3 0x1720 128)
  upd G4 0x4660 (rd G4 0x2200 2048)

theorem prefix_then (hR : HaltOk R) {w : World} {M : Nat → UInt8} {Q : Frame.State → Prop}
    {X : EvmStmt} (hX : EvmHoare fns ctx rank hidden (Line w (bankMem M) []) Q R X) :
    EvmHoare fns ctx rank hidden (Line w M []) Q R
      (.seq (EvmDsl.mstore (EvmDsl.pushNat 0x4000) (EvmDsl.pushNat 0))
      (.seq (EvmDsl.mstore (EvmDsl.pushNat 0x4020) (EvmDsl.pushNat 1))
      (.seq (EvmDsl.mcopy (EvmDsl.pushNat 0x4040) (EvmDsl.pushNat 0x400) (EvmDsl.pushNat 1312))
      (.seq (EvmDsl.mcopy (EvmDsl.pushNat 0x4560) (EvmDsl.pushNat 0x1320) (EvmDsl.pushNat 128))
      (.seq (EvmDsl.mcopy (EvmDsl.pushNat 0x45e0) (EvmDsl.pushNat 0x1720) (EvmDsl.pushNat 128))
      (.seq (EvmDsl.mcopy (EvmDsl.pushNat 0x4660) (EvmDsl.pushNat 0x2200) (EvmDsl.pushNat 2048))
        X)))))) :=
  hoare_seq (put_hoare hR _ _ (by decide) (by decide)) (hoare_seq (put_hoare hR _ _ (by decide) (by decide))
    (hoare_seq (copy_hoare hR _ _ _ (by decide) (by decide) (by decide))
    (hoare_seq (copy_hoare hR _ _ _ (by decide) (by decide) (by decide))
    (hoare_seq (copy_hoare hR _ _ _ (by decide) (by decide) (by decide))
    (hoare_seq (copy_hoare hR _ _ _ (by decide) (by decide) (by decide)) hX)))))

theorem bank_low (M : Nat → UInt8) : Low M (bankMem M) := by
  have l0 : Low M M := fun _ _ => rfl
  exact ((((l0.upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).upd _
    (by decide) |>.upd _ (by decide)

/-- The bank holds the 119 inputs. -/
theorem bank_regs {M : Nat → UInt8} {inp : Nat → F} (hk : KIn M inp) (hi : Inputs inp) :
    ∀ r, r < 119 → val (bankMem M) (0x4000 + 32 * r) = rep (inp r) := by
  intro r hr
  have l0 : Low M M := fun _ _ => rfl
  let G0 := upd M 0x4000 (word 0)
  let G1 := upd G0 0x4020 (word 1)
  let G2 := upd G1 0x4040 (rd G1 0x400 1312)
  let G3 := upd G2 0x4560 (rd G2 0x1320 128)
  let G4 := upd G3 0x45e0 (rd G3 0x1720 128)
  have L1 : Low M G1 := (l0.upd _ (by decide)).upd _ (by decide)
  have L2 : Low M G2 := L1.upd _ (by decide)
  have L3 : Low M G3 := L2.upd _ (by decide)
  have L4 : Low M G4 := L3.upd _ (by decide)
  show val (upd G4 0x4660 (rd G4 0x2200 2048)) _ = _
  by_cases h51 : 51 ≤ r
  · by_cases h115 : 115 ≤ r
    · rw [val_upd_far _ _ (by rw [rd_length]; omega), val_upd_far _ _ (by rw [rd_length]; omega),
        val_upd_far _ _ (by rw [rd_length]; omega), val_upd_far _ _ (by rw [rd_length]; omega),
        val_upd_far _ _ (by rw [word_length]; omega), val_upd_far _ _ (by rw [word_length]; omega)]
      have := hk.saved (r - 115) (by omega)
      rwa [show 115 + (r - 115) = r by omega] at this
    · rw [show 0x4000 + 32 * r = 0x4660 + 32 * (r - 51) by omega, val_copy _ 0x4660 0x2200 2048 (r - 51) (by omega),
        L4.val (by omega), hk.corr _ (by omega), show 51 + (r - 51) = r by omega]
  · rw [val_upd_far _ _ (by rw [rd_length]; omega)]
    by_cases h47 : 47 ≤ r
    · rw [show 0x4000 + 32 * r = 0x45e0 + 32 * (r - 47) by omega, val_copy _ 0x45e0 0x1720 128 (r - 47) (by omega),
        L3.val (by omega), hk.lanesV _ (by omega), show 47 + (r - 47) = r by omega]
    · rw [val_upd_far _ _ (by rw [rd_length]; omega)]
      by_cases h43 : 43 ≤ r
      · rw [show 0x4000 + 32 * r = 0x4560 + 32 * (r - 43) by omega, val_copy _ 0x4560 0x1320 128 (r - 43) (by omega),
          L2.val (by omega), hk.lanesU _ (by omega), show 43 + (r - 43) = r by omega]
      · rw [val_upd_far _ _ (by rw [rd_length]; omega)]
        by_cases h2 : 2 ≤ r
        · rw [show 0x4000 + 32 * r = 0x4040 + 32 * (r - 2) by omega, val_copy _ 0x4040 0x400 1312 (r - 2) (by omega),
            L1.val (by omega), hk.points _ (by omega), show 2 + (r - 2) = r by omega]
        · rw [val_upd_far _ _ (by rw [rd_length]; omega)]
          by_cases h1 : r = 1
          · subst h1
            rw [val_word _ _ (show (1 : Nat) < 2 ^ 256 by decide), hi.one, rep_one]
          · obtain rfl : r = 0 := by omega
            rw [val_upd_far _ _ (by rw [word_length]; omega),
              val_word _ _ (show (0 : Nat) < 2 ^ 256 by decide), hi.zero, rep_zero]

/-! ## The loop -/

/-- The stream word under the position `0xc00` holds. -/
def pairV (G : Nat → UInt8) : Nat := val G (val G 0xc00)

theorem pair_run (cd : Bytes) (G : Nat → UInt8) (st : List Nat) :
    prun cd pairS (G, st) = some (G, pairV G :: st) := rfl

theorem cond_run (cd : Bytes) (G : Nat → UInt8) (st : List Nat) :
    prun cd (EvmDsl.eShr pairS (EvmDsl.pushNat 255)) (G, st) = some (G, (pairV G >>> 255) :: st) := rfl

theorem x_run (cd : Bytes) (G : Nat → UInt8) (st : List Nat) :
    prun cd xS (G, st) = some (G, val G ((pairV G >>> 240) &&& 32767) :: st) := rfl

theorem y_run (cd : Bytes) (G : Nat → UInt8) (st : List Nat) :
    prun cd yS (G, st) = some (G, val G ((pairV G >>> 224) &&& 65535) :: st) := rfl

theorem xor_store_run (cd : Bytes) (G : Nat → UInt8) :
    prun cd (EvmDsl.mstore (EvmDsl.eMload (EvmDsl.pushNat 0xc20)) (EvmDsl.eXor xS yS)) (G, []) =
      some (upd G (val G 0xc20) (word (val G ((pairV G >>> 240) &&& 32767) ^^^
        val G ((pairV G >>> 224) &&& 65535))), []) := rfl

theorem store_run (cd : Bytes) (G : Nat → UInt8) (v : Nat) :
    prun cd (.seq (EvmDsl.eMload (EvmDsl.pushNat 0xc20)) (.prim (.coreOp 0x52))) (G, [v]) =
      some (upd G (val G 0xc20) (word v), []) := rfl

theorem incs_run (cd : Bytes) (G : Nat → UInt8) :
    prun cd (.seq (incS 0xc00 4) (incS 0xc20 32)) (G, []) =
      some (upd (upd G 0xc00 (word ((val G 0xc00 + 4) % 2 ^ 256))) 0xc20
        (word ((val (upd G 0xc00 (word ((val G 0xc00 + 4) % 2 ^ 256))) 0xc20 + 32) % 2 ^ 256)), []) := rfl

theorem more_run (cd : Bytes) (G : Nat → UInt8) (N : Nat) :
    prun cd (EvmDsl.eLt (EvmDsl.eMload (EvmDsl.pushNat 0xc00)) (EvmDsl.pushNat N)) (G, []) =
      some (G, [if val G 0xc00 < N % 2 ^ 256 then 1 else 0]) := by
  simp only [EvmDsl.eLt, EvmDsl.binOp, EvmDsl.seqList, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat,
    Option.bind_some]
  rfl

variable (plan : P3ExitRegular.Sparse) (inp : Nat → F) (O T2 : Nat)

/-- After `j` operations: the position and destination slots, the stream, the registers below
`119 + j` holding their `den` values, and the two words the return reads besides. -/
structure Inv (G : Nat → UInt8) (j : Nat) : Prop where
  le : j ≤ plan.ops.length
  pos : val G 0xc00 = 0x8000 + 4 * j
  dst : val G 0xc20 = 0x4000 + 32 * (119 + j)
  stream : ∀ k, k < (plan.ops.length + 7) / 8 → val G (0x8000 + 32 * k) = wordOf plan.ops k
  regs : ∀ r, r < 119 + j → val G (0x4000 + 32 * r) = rep (den 119 (opsOf plan) inp r)
  off : val G 0xa80 = O
  t2 : val G 0xc40 = T2

theorem opsOf_get {k : Nat} {o : Nat × Nat × Nat} (h : plan.ops[k]? = some o) :
    (opsOf plan)[k]? = some (o.1 == 1, o.2) := by
  simp [opsOf, h]

/-- The register an operation writes, and every byte from 96 on outside it, kept. -/
structure Wrote (G G' : Nat → UInt8) (j : Nat) : Prop where
  val : val G' (0x4000 + 32 * (119 + j)) = rep (den 119 (opsOf plan) inp (119 + j))
  rest : ∀ k, 96 ≤ k → (k < 0x4000 + 32 * (119 + j) ∨ 0x4000 + 32 * (119 + j) + 32 ≤ k) → G' k = G k

theorem Inv.next {G G' : Nat → UInt8} {j : Nat} (hf : Fits plan) (h : Inv plan inp O T2 G j)
    (hj : j < plan.ops.length) (hw : Wrote plan inp G G' j) :
    Inv plan inp O T2 (upd (upd G' 0xc00 (word ((val G' 0xc00 + 4) % 2 ^ 256))) 0xc20
        (word ((val (upd G' 0xc00 (word ((val G' 0xc00 + 4) % 2 ^ 256))) 0xc20 + 32) % 2 ^ 256))) (j + 1) := by
  have room := hf.room
  have keep (a : Nat) (ha : 96 ≤ a) (hb : a + 32 ≤ 0x4000 + 32 * (119 + j) ∨ 0x4000 + 32 * (119 + j) + 32 ≤ a) :
      val G' a = val G a := val_congr fun k h1 h2 => hw.rest k (by omega) (by omega)
  have p0 : val G' 0xc00 = 0x8000 + 4 * j := by rw [keep _ (by omega) (by omega), h.pos]
  have d0 : val (upd G' 0xc00 (word ((val G' 0xc00 + 4) % 2 ^ 256))) 0xc20 = 0x4000 + 32 * (119 + j) := by
    rw [val_upd_apart _ _ (word_length _) (by omega), keep _ (by omega) (by omega), h.dst]
  rw [d0, p0]
  have far (H : Nat → UInt8) (b : Nat) (hb : b + 32 ≤ 0xc00 ∨ 0xc40 ≤ b) :
      val (upd (upd H 0xc00 (word ((0x8000 + 4 * j + 4) % 2 ^ 256))) 0xc20
        (word ((0x4000 + 32 * (119 + j) + 32) % 2 ^ 256))) b = val H b := by
    rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega)]
  refine ⟨by omega, ?_, ?_, fun k hk => ?_, fun r hr => ?_, ?_, ?_⟩
  · rw [val_upd_apart _ _ (word_length _) (by omega), val_word _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [val_word _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.mod_eq_of_lt (by omega)]; omega
  · have : k < 64 := by omega
    rw [far _ _ (by omega), keep _ (by omega) (by omega), h.stream k hk]
  · rw [far _ _ (by omega)]
    by_cases e : r = 119 + j
    · subst e; exact hw.val
    · rw [keep _ (by omega) (by omega), h.regs r (by omega)]
  · rw [far _ _ (by omega), keep _ (by omega) (by omega), h.off]
  · rw [far _ _ (by omega), keep _ (by omega) (by omega), h.t2]

/-- What the loop reads at operation `j`. -/
theorem decode_at {G : Nat → UInt8} {j : Nat} (hf : Fits plan) (h : Inv plan inp O T2 G j)
    (hj : j < plan.ops.length) {op l r : Nat} (ho : plan.ops[j]? = some (op, l, r)) :
    pairV G >>> 255 = op ∧ (pairV G >>> 240) &&& 32767 = 0x4000 + 32 * l ∧
      (pairV G >>> 224) &&& 65535 = 0x4000 + 32 * r := by
  have hb := hf.bound
  have hor := hf.ops j _ ho
  have room := hf.room
  obtain ⟨x, hx, hv⟩ := val_code G (0x8000 + 4 * j)
  have hk : j / 8 < (plan.ops.length + 7) / 8 := by omega
  have e4 := rd4 G (0x8000 + 32 * (j / 8)) (j % 8) (Nat.mod_lt _ (by decide))
  rw [h.stream _ hk, wordOf_slot hb _ _ (Nat.mod_lt _ (by decide)),
    show 0x8000 + 32 * (j / 8) + 4 * (j % 8) = 0x8000 + 4 * j by omega] at e4
  have hs : slot plan.ops (j / 8) (j % 8) = code (op, l, r) := by
    unfold slot; rw [show 8 * (j / 8) + j % 8 = j by omega, ho]
  rw [hs] at e4
  rw [e4] at hv
  unfold pairV
  rw [h.pos]
  exact decode_code (by simp at hor; omega) (by simp at hor; omega) hx hv

section Body
variable {w : World}

theorem hoare_and {P : Prop} {Pre Q : Frame.State → Prop} {X : EvmStmt}
    (h : P → EvmHoare fns ctx rank hidden Pre Q R X) :
    EvmHoare fns ctx rank hidden (fun t => P ∧ Pre t) Q R X := fun s ⟨e, hs⟩ => h e s hs

/-- **One operation** of the loop, with its two increments. -/
theorem body_step (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    (hf : Fits plan) {G : Nat → UInt8} {j : Nat} (h : Inv plan inp O T2 G j)
    (hj : j < plan.ops.length) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ Inv plan inp O T2 G' (j + 1)) R bodyS := by
  obtain ⟨⟨op, l, r⟩, ho⟩ : ∃ o, plan.ops[j]? = some o := ⟨_, List.getElem?_eq_getElem hj⟩
  have hor := hf.ops j _ ho
  simp only at hor
  obtain ⟨hop, hl, hr⟩ := hor
  have room := hf.room
  obtain ⟨d1, d2, d3⟩ := decode_at plan inp O T2 hf h hj ho
  have hX : val G ((pairV G >>> 240) &&& 32767) = rep (den 119 (opsOf plan) inp l) := by
    rw [d2, h.regs l hl]
  have hY : val G ((pairV G >>> 224) &&& 65535) = rep (den 119 (opsOf plan) inp r) := by
    rw [d3, h.regs r hr]
  have hden : den 119 (opsOf plan) inp (119 + j) =
      opVal (op == 1) (den 119 (opsOf plan) inp l) (den 119 (opsOf plan) inp r) :=
    den_at (opsOf plan) inp (by omega) (by rw [show 119 + j - 119 = j by omega]; exact opsOf_get plan ho)
      (by omega) (by omega)
  have hreg : 0x4000 + 32 * (119 + j) + 32 ≤ 0x8000 := by omega
  have sQ : Stable (fun s => ∃ G', Line w G' [] s ∧ Wrote plan inp G G' j) :=
    fun s t ⟨G', hs, hw⟩ k e => ⟨G', line_stable w G' [] s t hs k e, hw⟩
  refine hoare_seq (M := fun s => ∃ G', Line w G' [] s ∧ Wrote plan inp G G' j) ?_ ?_
  · refine hoare_seq (prun_sound hR _ (σ := (G, [op])) (by rw [cond_run, d1])) ?_
    refine hoare_weaken (fun s hs => P3OrdinaryRun.branch_of_line (Ib := fun t => op = 1 ∧ Line w G [] t)
      (Q := fun t => op = 0 ∧ Line w G [] t) (fun hc t ht => ⟨by omega, ht⟩) (fun hc t ht => ⟨hc, ht⟩) hs)
      (fun _ h => h) (fun _ h => h) (hoare_if hR sQ (hoare_and fun e1 => ?_) (hoare_and fun e0 => ?_))
    · -- a product
      subst e1
      show EvmHoare _ _ _ _ _ _ _ (.seq (P3Wide.times xS yS)
        (.seq (EvmDsl.eMload (EvmDsl.pushNat 0xc20)) (.prim (.coreOp 0x52))))
      have ha := prun_sound (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w) hR xS
        (σ := (G, [rep (den 119 (opsOf plan) inp l)])) (by rw [x_run, hX])
      have hb := prun_sound (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w) hR yS
        (σ := (G, [rep (den 119 (opsOf plan) inp r), rep (den 119 (opsOf plan) inp l)])) (by rw [y_run, hY])
      refine hoare_seq (times_rep hR hfn hrank ha hb) ?_
      refine hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht, ?_⟩) (fun _ h => h)
        (prun_sound hR _ (store_run ctx.calldata _ _))
      have v20 : val (scratch G (rep (den 119 (opsOf plan) inp l)) (rep (den 119 (opsOf plan) inp r))) 0xc20 =
          0x4000 + 32 * (119 + j) := by
        rw [val_congr fun k h1 _ => scratch_frame _ _ _ _ (by omega), h.dst]
      rw [v20]
      refine ⟨?_, fun k hk hk' => ?_⟩
      · rw [val_word _ _ (rep_lt _), hden]; rfl
      · dsimp only
        rw [upd_apart _ _ _ (by rw [word_length]; omega), scratch_frame _ _ _ _ hk]
    · -- a sum
      subst e0
      refine hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht, ?_⟩) (fun _ h => h)
        (prun_sound hR _ (xor_store_run ctx.calldata G))
      rw [h.dst, hX, hY]
      refine ⟨?_, fun k hk hk' => upd_apart _ _ _ (by rw [word_length]; omega)⟩
      rw [val_word _ _ (Nat.xor_lt_two_pow (rep_lt _) (rep_lt _)), hden, ← rep_add]; rfl
  · refine P3OrdinaryRun.hoare_ex fun G' => ?_
    intro s ⟨hs, hw⟩
    exact hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht, Inv.next plan inp O T2 hf h hj hw⟩)
      (fun _ h => h) (prun_sound hR _ (incs_run ctx.calldata G')) s hs

/-- **The loop** runs every operation. -/
theorem loop_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (hf : Fits plan) :
    EvmHoare fns ctx rank hidden (fun s => ∃ G j, Line w G [] s ∧ Inv plan inp O T2 G j)
      (fun s => ∃ G, Line w G [] s ∧ Inv plan inp O T2 G plan.ops.length) R
      (.whileNz (EvmDsl.eLt (EvmDsl.eMload (EvmDsl.pushNat 0xc00))
        (EvmDsl.pushNat (0x8000 + 4 * plan.ops.length))) bodyS) := by
  have room := hf.room
  refine hoare_while hR hE
    (Ib := fun s => ∃ G j, Line w G [] s ∧ Inv plan inp O T2 G j ∧ j < plan.ops.length)
    (fun s t ⟨G, j, hs, ha⟩ k e => ⟨G, j, line_stable w G [] s t hs k e, ha⟩) ?_ ?_
  · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun j => ?_
    intro s ⟨hs, ha⟩
    have spec := prun_sound (fns := fns) (rank := rank) (hidden := hidden) (w := w) hR _
      (more_run ctx.calldata G (0x8000 + 4 * plan.ops.length)) s hs
    revert spec
    cases evalStmt fns ctx rank (EvmDsl.eLt (EvmDsl.eMload (EvmDsl.pushNat 0xc00))
        (EvmDsl.pushNat (0x8000 + 4 * plan.ops.length))) hidden s with
    | halt out => exact id
    | cont s' =>
      intro spec
      rw [ha.pos, Nat.mod_eq_of_lt (show 0x8000 + 4 * plan.ops.length < 2 ^ 256 by omega)] at spec
      refine P3OrdinaryRun.branch_of_line (fun hc t ht => ⟨G, j, ht, ha, ?_⟩) (fun hc t ht => ⟨G, ht, ?_⟩) spec
      · by_cases h' : 0x8000 + 4 * j < 0x8000 + 4 * plan.ops.length
        · omega
        · rw [ite_eq_right h'] at hc; exact absurd rfl hc
      · have hj : plan.ops.length ≤ j := by
          by_cases h' : 0x8000 + 4 * j < 0x8000 + 4 * plan.ops.length
          · rw [ite_eq_left h'] at hc; exact absurd hc (by decide)
          · omega
        have := ha.le
        obtain rfl : j = plan.ops.length := by omega
        exact ha
  · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun j => ?_
    intro s ⟨hs, ha, hj⟩
    exact hoare_weaken (fun _ h => h) (fun t ⟨G', ht, hg⟩ => ⟨G', j + 1, ht, hg⟩) (fun _ h => h)
      (body_step plan inp O T2 hR hfn hrank hf ha hj) s hs

end Body

/-! ## The return and the whole tail -/

theorem ret_store_run (cd : Bytes) (G : Nat → UInt8) (at_ a b : Nat) :
    prun cd (EvmDsl.mstore (EvmDsl.pushNat at_)
      (EvmDsl.eXor (EvmDsl.eMload (EvmDsl.pushNat a)) (EvmDsl.eMload (EvmDsl.pushNat b)))) (G, []) =
      some (upd G (at_ % 2 ^ 256) (word (val G (a % 2 ^ 256) ^^^ val G (b % 2 ^ 256))), []) := by
  have px (F : Nat → UInt8) (x y : Nat) (st : List Nat) :
      pstep cd (.coreOp 0x18) (F, x :: y :: st) = some (F, (x ^^^ y) :: st) := rfl
  simp only [EvmDsl.mstore, EvmDsl.eXor, EvmDsl.binOp, EvmDsl.seqList, EvmDsl.eMload, EvmDsl.unOp, prun,
    prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload, pstep_mstore, px]

section Ret
variable {w : World}

theorem ret_spec (hf : Fits plan) {G : Nat → UInt8} (h : Inv plan inp O T2 G plan.ops.length) :
    EvmHoare fns ctx rank 0 (Line w G []) (fun _ => False)
      (Returns (word (O ^^^ rep (den 119 (opsOf plan) inp plan.offset)) ++
        word (T2 ^^^ rep (den 119 (opsOf plan) inp plan.linearAt))))
      (EvmDsl.returnWords [
        EvmDsl.eXor (EvmDsl.eMload (EvmDsl.pushNat 0xa80)) (EvmDsl.eMload (EvmDsl.pushNat (0x4000 + 32 * plan.offset))),
        EvmDsl.eXor (EvmDsl.eMload (EvmDsl.pushNat 0xc40))
          (EvmDsl.eMload (EvmDsl.pushNat (0x4000 + 32 * plan.linearAt)))]) := by
  have hR := returns_haltOk (word (O ^^^ rep (den 119 (opsOf plan) inp plan.offset)) ++
        word (T2 ^^^ rep (den 119 (opsOf plan) inp plan.linearAt)))
  have room := hf.room
  have ho := hf.offset
  have hl := hf.linear
  show EvmHoare _ _ _ _ _ _ _
    (.seq (EvmDsl.mstore (EvmDsl.pushNat 3072) (EvmDsl.eXor (EvmDsl.eMload (EvmDsl.pushNat 0xa80))
        (EvmDsl.eMload (EvmDsl.pushNat (0x4000 + 32 * plan.offset)))))
      (.seq (EvmDsl.mstore (EvmDsl.pushNat 3104) (EvmDsl.eXor (EvmDsl.eMload (EvmDsl.pushNat 0xc40))
          (EvmDsl.eMload (EvmDsl.pushNat (0x4000 + 32 * plan.linearAt)))))
        (.seq (EvmDsl.pushNat 64) (.seq (EvmDsl.pushNat 3072) (.halt .returnOp)))))
  have m1 : (0x4000 + 32 * plan.offset) % 2 ^ 256 = 0x4000 + 32 * plan.offset := Nat.mod_eq_of_lt (by omega)
  have m2 : (0x4000 + 32 * plan.linearAt) % 2 ^ 256 = 0x4000 + 32 * plan.linearAt := Nat.mod_eq_of_lt (by omega)
  have e1 := ret_store_run ctx.calldata G 3072 0xa80 (0x4000 + 32 * plan.offset)
  rw [m1, h.off, h.regs _ hf.offset] at e1
  let G1 := upd G (3072 % 2 ^ 256) (word (O ^^^ rep (den 119 (opsOf plan) inp plan.offset)))
  have e2 := ret_store_run ctx.calldata G1 3104 0xc40 (0x4000 + 32 * plan.linearAt)
  have v1 : val G1 (0xc40 % 2 ^ 256) = T2 := by
    show val (upd G _ _) _ = _
    rw [val_upd_apart _ _ (word_length _) (by decide), h.t2]
  have v2 : val G1 ((0x4000 + 32 * plan.linearAt) % 2 ^ 256) = rep (den 119 (opsOf plan) inp plan.linearAt) := by
    show val (upd G _ _) _ = _
    rw [m2, val_upd_apart _ _ (word_length _) (by omega), h.regs _ hf.linear]
  rw [v1, v2] at e2
  refine hoare_seq (prun_sound hR _ e1) (hoare_seq (prun_sound hR _ e2)
    (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata 64 _ []))
      (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata 3072 _ [_])) (line_return ?_))))
  exact rd_two_words _ _ _

end Ret


/-- **The extra kernel on the EVM.** For a plan that `Fits`, from memory `M` holding the kernel's
inputs `inp` where `extra` copies them from (`KIn`), `P3ExitRegular.extra plan` returns the round
evaluator's constant word at `0xa80` XOR the packed value of register `plan.offset`, then its
matrix word at `0xc40` XOR the packed value of register `plan.linearAt`, the registers being those
of the operation list `opsOf plan` over `inp`; or it halts exceptionally. -/
theorem extra_spec {ctx : CallContext} (plan : P3ExitRegular.Sparse) (hf : Fits plan) {inp : Nat → F}
    (hi : Inputs inp) {w : World} {M : Nat → UInt8} (hk : KIn M inp) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (Line w M []) (fun _ => False)
      (Returns (word (val M 0xa80 ^^^ rep (den 119 (opsOf plan) inp plan.offset)) ++
        word (val M 0xc40 ^^^ rep (den 119 (opsOf plan) inp plan.linearAt))))
      (P3ExitRegular.extra plan) := by
  have hR := returns_haltOk (word (val M 0xa80 ^^^ rep (den 119 (opsOf plan) inp plan.offset)) ++
        word (val M 0xc40 ^^^ rep (den 119 (opsOf plan) inp plan.linearAt)))
  have hE := returns_error (word (val M 0xa80 ^^^ rep (den 119 (opsOf plan) inp plan.offset)) ++
        word (val M 0xc40 ^^^ rep (den 119 (opsOf plan) inp plan.linearAt)))
  have room := hf.room
  have hb := hf.bound
  have nb : (plan.ops.length + 7) / 8 ≤ 64 := by omega
  rw [extra_eq]
  refine prefix_then hR ?_
  let S := streamMem (bankMem M) (wordOf plan.ops) ((plan.ops.length + 7) / 8)
  have sLow : ∀ k, k < 0x8000 → S k = bankMem M k := stream_low _ _ _ nb
  refine hoare_seq (prun_sound hR _ (stream_run ctx.calldata (wordOf plan.ops) _ (bankMem M) [])) ?_
  refine hoare_seq (put_hoare hR 0xc00 0x8000 (by decide) (by decide))
    (hoare_seq (put_hoare hR 0xc20 0x4ee0 (by decide) (by decide)) ?_)
  let G0 := upd (upd S 0xc00 (word 0x8000)) 0xc20 (word 0x4ee0)
  have far (b : Nat) (hb : b + 32 ≤ 0xc00 ∨ 0xc40 ≤ b) : val G0 b = val S b := by
    show val (upd (upd S _ _) _ _) _ = _
    rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega)]
  have lowv (b : Nat) (hb : b + 32 ≤ 0x8000) : val S b = val (bankMem M) b :=
    val_congr fun k _ h2 => sLow k (by omega)
  have inv0 : Inv plan inp (val M 0xa80) (val M 0xc40) G0 0 := by
    refine ⟨Nat.zero_le _, ?_, ?_, fun k hk => ?_, fun r hr => ?_, ?_, ?_⟩
    · show val (upd (upd S _ _) _ _) _ = _
      rw [val_upd_apart _ _ (word_length _) (by decide), val_word _ _ (by decide)]
    · show val (upd (upd S _ _) _ _) _ = _
      rw [val_word _ _ (by decide)]
    · rw [far _ (by omega), stream_val _ _ _ nb k hk, Nat.mod_eq_of_lt (wordOf_lt hb k)]
    · rw [far _ (by omega), lowv _ (by omega), bank_regs hk hi r (by omega)]
      unfold den; rw [ite_eq_left (by omega)]
    · rw [far _ (by omega), lowv _ (by omega), (bank_low M).val (by decide)]
    · rw [far _ (by omega), lowv _ (by omega), (bank_low M).val (by decide)]
  refine hoare_seq (hoare_weaken (fun s hs => ⟨G0, 0, hs, inv0⟩) (fun _ h => h) (fun _ h => h)
    (loop_spec plan inp (val M 0xa80) (val M 0xc40) hR hE fns_zero (by decide) hf)) ?_
  refine P3OrdinaryRun.hoare_ex fun G => ?_
  intro s ⟨hs, hg⟩
  exact ret_spec plan inp _ _ hf hg s hs

/-! ## The ExitP kernel -/

section Kernel
open Dreggference.Evm.P3OrdinaryTape (Dag Wf Ext tables_spec run_spec wf_empty lookup Form)
open Dreggference.Evm.P3ExitTape

/-- The compiled kernel's dag is well formed and holds both result nodes. -/
theorem kernel_dag : ∃ c m dag, kernelCompile.run {} = ((c, m), dag) ∧ Wf kernelInputs dag ∧
    c < kernelInputs + dag.ops.size ∧ m < kernelInputs + dag.ops.size := by
  letI : LawfulCommRing Unit := P3OrdinaryTape.zeroRing
  have two : ∀ x : Unit, add x x = zero := fun _ => rfl
  have hi : Inputs (fun _ => ()) := ⟨rfl, rfl⟩
  rcases hK : kernelCompile.run {} with ⟨⟨c, m⟩, dag⟩
  refine ⟨c, m, dag, rfl, ?_⟩
  have h := hK
  unfold kernelCompile at h
  rw [P3OrdinaryTape.run_bind] at h
  rcases hT : (kernelPoints.mapM (P3OrdinaryTape.eqT kernelInputs)).run {} with ⟨tables, d₁⟩
  obtain ⟨w₁, -, len, hold⟩ := tables_spec two hi kernelPoints (by decide) {} tables d₁
    (wf_empty (by decide)) hT
  rw [hT, P3OrdinaryTape.run_bind] at h
  have hl := fun t i => P3OrdinaryTape.lookup_pts (d := d₁) hi (show 2 ≤ kernelInputs by decide) len hold t i
  rcases hC : (offsetForm.run kernelInputs (lookup kernelInputs tables)).run d₁ with ⟨c', d₂⟩
  obtain ⟨w₂, e₂, l₂, -⟩ := run_spec two hi d₁ (lookup kernelInputs tables) (fun t i => (hl t i).1)
    offsetForm d₁ w₁ (Ext.refl _) c' d₂ hC
  rw [hC, P3OrdinaryTape.run_bind] at h
  rcases hM : (linearForm.run kernelInputs (lookup kernelInputs tables)).run d₂ with ⟨m', d₃⟩
  obtain ⟨w₃, e₃, l₃, -⟩ := run_spec two hi d₁ (lookup kernelInputs tables) (fun t i => (hl t i).1)
    linearForm d₂ w₂ e₂ m' d₃ hM
  rw [hM] at h
  simp only [StateT.run, pure, StateT.pure] at h
  obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  have := e₃.1
  exact ⟨w₃, by omega, l₃⟩

/-- `kernelTight`, which the build evaluates (`#assert_pinned_exit`), gives `Fits kernel`. -/
theorem kernel_fits (ht : kernelTight = true) : Fits kernel := by
  obtain ⟨c, m, dag, hK, w, hc, hm⟩ := kernel_dag
  have room : 119 + kernel.ops.length ≤ 512 := by
    unfold kernelTight at ht
    rw [Bool.and_eq_true] at ht
    have h := of_decide_eq_true ht.2
    rw [show kernelInputs = 119 from rfl] at h
    exact h
  have hlen : kernel.ops.length = dag.ops.size := by
    unfold kernel; rw [hK]; simp
  refine ⟨fun k o ho => ?_, room, ?_, ?_⟩
  · have ho' := ho
    unfold kernel at ho'
    rw [hK] at ho'
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ho'
    obtain ⟨⟨b, x, y⟩, hk, rfl⟩ := ho'
    have hk' : dag.ops[k]? = some (b, x, y) := by rw [← Array.getElem?_toList]; exact hk
    have := w.reads k _ hk'
    refine ⟨?_, this.1, this.2⟩
    show (if b then 1 else 0) ≤ 1
    split <;> omega
  · unfold kernel; rw [hK]; simp only; rw [show kernelInputs = 119 from rfl] at hc; rw [← hlen] at hc
    unfold kernel at hc; rw [hK] at hc; exact hc
  · unfold kernel; rw [hK]; simp only; rw [show kernelInputs = 119 from rfl] at hm; rw [← hlen] at hm
    unfold kernel at hm; rw [hK] at hm; exact hm

theorem opsOf_kernel : opsOf kernel = kernelOps := by unfold opsOf kernelOps; rfl

/-- **The extra kernel of the deployed ExitP round evaluator**: from memory holding the 119 inputs
`kernelRegs u v g` where `extra` reads them (`KIn`), `P3ExitRegular.extra kernel` returns the
round evaluator's two words at `0xa80` and `0xc40`, each XORed with the packed value of a kernel
form over the inputs and the equality tables of `kernelPoints` (`kernelNaive`, which
`P3ExitDummy.kernel_dummy` identifies with the round gates of ports 22 and 23's share), or halts
exceptionally. `kernelTight` is evaluated on every build; `KIn` is what the round evaluator
before `extra` must leave, which is not proved. -/
theorem kernel_spec (ht : kernelTight = true) {ctx : CallContext} (u v : List F) (g : F) {w : World}
    {M : Nat → UInt8} (hk : KIn M (kernelRegs u v g)) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (Line w M []) (fun _ => False)
      (Returns (word (val M 0xa80 ^^^ rep (kernelNaive.1.eval (kernelVal (kernelRegs u v g)))) ++
        word (val M 0xc40 ^^^ rep (kernelNaive.2.eval (kernelVal (kernelRegs u v g))))))
      (P3ExitRegular.extra kernel) := by
  have two : ∀ x : F, add x x = zero := fun x =>
    P3WideField.rep_inj (by rw [rep_add, Nat.xor_self, rep_zero])
  have h := extra_spec kernel (kernel_fits ht) (kernelRegs_lawful u v g) hk (ctx := ctx) (w := w)
  rw [opsOf_kernel, show (119 : Nat) = kernelInputs from rfl, (kernel_at_point two u v g).1,
    (kernel_at_point two u v g).2] at h
  exact h

end Kernel

#assert_std_axioms extra_spec loop_spec body_step bank_regs line_mcopy kernel_fits kernel_spec

end Dreggference.Evm.P3ExitExtra
