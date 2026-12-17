-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3AirFinish
import Dreggference.Evm.P3AirMaskLoop

/-!
# The AIR verifiers' Fiat-Shamir transcript, step by step

Both AIR verifier contracts keep a 32-byte Keccak state at `state = 0x800` and the nine low bytes of
a domain word just below it (`pre tag` stores the word at `state - 32`). Each step hashes those nine
bytes, the state and possibly call data, and the next challenge is the field element whose three
little-endian limbs are the state's first 24 bytes:

* `absorbS src len` (the contracts' salted `absorb`): copy `len` call-data bytes from `src` to
  `state + 32`, then `state ← keccak(salt ‖ state ‖ data)`;
* `digestS` (`put state (digest (c 32))`): `state ← keccak(salt ‖ state)`;
* `squeeze dst`: `dst ← ` the packed word of `chal state`;
* `save offset`: the state's first 24 bytes to `raw + offset + 24 j`, the evaluators' call data.

This module defines those values as functions of bytes (`le8`, `fld`, `chal`, `hashB`), proves
each step's straight-line run (`absorb_run`, `digest_run`, `squeeze_run`, `save_run`), and the
counted loop `loop n body` once (`loop_spec`).
-/

namespace Dreggference.Evm.P3AirTranscript
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd rd_upd_same)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length rd_upd_apart)
open Dreggference.Evm.P3GateField (F limbs)
open Dreggference.Evm.P3WideField (rep rep_lt coeff)
open Dreggference.Evm.P3WideRead (hp hq Rows Limbs readV readV_eq rowA)
open Dreggference.Evm.P3OrdinaryPublic (Le8 cdw testBit_toNat sliceD_get)
open Dreggference.Evm.P3AirMaskTable (small_mod big)
open Dreggference.Evm.P3OrdinaryNibble (up_apart)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dsig.BinField (GF2_64)
set_option autoImplicit false

/-! ## Field elements from bytes -/

/-- The eight bytes of `bs` from `a` on, read little-endian. -/
def le8 (bs : Bytes) (a : Nat) : Nat := Bytes.toNat (bs.sliceD a 8 0).reverse

theorem sliceD_length (bs : Bytes) (a n : Nat) : (bs.sliceD a n 0).length = n := by
  simp [List.sliceD]

theorem le8_lt (bs : Bytes) (a : Nat) : le8 bs a < 2 ^ 64 := by
  have := Bytes.toNat_lt (bs.sliceD a 8 0).reverse
  rw [List.length_reverse, sliceD_length] at this
  exact Nat.lt_of_lt_of_le this (by decide)

theorem le8_spec (bs : Bytes) (a : Nat) : Le8 bs a (le8 bs a) := by
  intro m hm
  apply UInt8.toNat_inj.1
  rw [UInt8.toNat_ofNat']
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, le8, testBit_toNat, List.reverse_reverse]
  by_cases hi : i < 8
  · have e : (bs.sliceD a 8 0).getD m 0 = bs.getD (a + m) 0 := by
      rw [List.getD_eq_getElem?_getD, sliceD_get bs 8 a m hm, Option.getD_some]
    rw [show (8 * m + i) / 8 = m by omega, show (8 * m + i) % 8 = i by omega, e]
    simp [hi]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt _)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [hi]

/-- The coefficient of `GF(2^64)` the eight bytes at `a` hold. -/
def gf (bs : Bytes) (a : Nat) : GF2_64 := ⟨le8 bs a, le8_lt bs a⟩

/-- **The field element whose three little-endian limbs are the 24 bytes of `bs` from `a`.** -/
def fld (bs : Bytes) (a : Nat) : F := limbs (gf bs a) (gf bs (a + 8)) (gf bs (a + 16))

theorem fld_limbs (bs : Bytes) (a : Nat) : Limbs bs a (fld bs a) := by
  intro k hk
  have e : ∀ k, k < 3 → (coeff (fld bs a) k).val = le8 bs (a + 8 * k) := by
    intro k hk
    rcases k with _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · omega
  rw [e k hk]
  exact le8_spec bs _

theorem slice_congr {bs bs' : Bytes} {a a' n : Nat} (h : ∀ i, i < n → bs.getD (a + i) 0 = bs'.getD (a' + i) 0) :
    bs.sliceD a n 0 = bs'.sliceD a' n 0 := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [sliceD_get bs n a i hi, sliceD_get bs' n a' i hi, h i hi]
  · rw [List.getElem?_eq_none (by rw [sliceD_length]; omega),
      List.getElem?_eq_none (by rw [sliceD_length]; omega)]

/-- `fld` reads only its 24 bytes. -/
theorem fld_congr {bs bs' : Bytes} {a a' : Nat} (h : ∀ i, i < 24 → bs.getD (a + i) 0 = bs'.getD (a' + i) 0) :
    fld bs a = fld bs' a' := by
  have e : ∀ o, o < 3 → le8 bs (a + 8 * o) = le8 bs' (a' + 8 * o) := fun o ho => by
    unfold le8
    rw [slice_congr (bs := bs) (bs' := bs') (a := a + 8 * o) (a' := a' + 8 * o) (n := 8)
      fun i hi => by simpa only [Nat.add_assoc] using h (8 * o + i) (by omega)]
  have e0 := e 0 (by decide)
  have e1 := e 1 (by decide)
  have e2 := e 2 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, show 8 * 2 = 16 from rfl] at e0 e1 e2
  unfold fld gf
  simp only [e0, e1, e2]

/-! ## The transcript's values -/

/-- The 32 bytes of a Keccak-256 hash, as `MSTORE` writes them. -/
def hashB (bs : Bytes) : Bytes := word (Bytes.keccak bs).toNat

theorem hashB_length (bs : Bytes) : (hashB bs).length = 32 := word_length _

/-- **The challenge** a state yields: the field element of its first 24 bytes. -/
def chal (s : Bytes) : F := fld s 0

/-! ## Straight-line steps -/

section Steps
open Dreggference.Evm.P3AirCommon
variable (cd : Bytes) (G : Nat → UInt8)

theorem pstep_keccak (a n : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x20) (G, a :: n :: st) = some (G, (Bytes.keccak (rd G a n)).toNat :: st) := rfl
theorem pstep_cdcopy (d o n : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x37) (G, d :: o :: n :: st) = some (upd G d (cd.sliceD o n 0), st) := rfl
theorem pstep_mcopy (d o n : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x5e) (G, d :: o :: n :: st) = some (upd G d (rd G o n), st) := rfl
theorem pstep_add (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x01) (G, a :: b :: st) = some (G, (a + b) % 2 ^ 256 :: st) := rfl
theorem pstep_mul (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x02) (G, a :: b :: st) = some (G, (a * b) % 2 ^ 256 :: st) := rfl

/-- A statement that pushes `v` from any memory agreeing with `G` below the state. -/
def Pure (x : EvmStmt) (v : Nat) : Prop :=
  ∀ H : Nat → UInt8, (∀ q, q < 0x800 → H q = G q) → prun cd x (H, []) = some (H, [v])

theorem pure_c {n : Nat} (hn : n < 2 ^ 64) : Pure cd G (c n) n := fun H _ => by
  simp only [c, prun_pushNat, small_mod hn]

theorem pure_g {p : Nat} (hp : p + 32 ≤ 0x800) : Pure cd G (g p) (val G p) := fun H hH => by
  simp only [g, c, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some,
    P3OrdinaryProg.pstep_mload, small_mod (show p < 2 ^ 64 by omega)]
  rw [val_congr fun k h1 h2 => hH k (by omega)]

/-- The contracts' salted `absorb`: copy `len` call-data bytes from `src` behind the state, then
hash the domain bytes, the state and the copy into the state. -/
def absorbS (src len : EvmStmt) : EvmStmt := EvmDsl.seqList [
  EvmDsl.calldataCopy (c (state + 32)) src len,
  put state (EvmDsl.eKeccakMem (c (state - 9)) (EvmDsl.eAdd (EvmDsl.eAdd (c 32) len) (c 9)))]

/-- The contracts' salted squeeze of a fresh state, `put state (digest (c 32))`. -/
def digestS : EvmStmt :=
  put state (EvmDsl.eKeccakMem (c (state - 9)) (EvmDsl.eAdd (c 32) (c 9)))

/-- The state after `absorbS`, from the domain bytes `z`, the state `s` and the copy. -/
theorem rd_absorb (bs : List UInt8) :
    rd (upd G 0x820 bs) 0x7f7 (9 + 32 + bs.length) = rd G 0x7f7 9 ++ rd G 0x800 32 ++ bs := by
  rw [rd_split, rd_split, rd_upd_apart _ _ _ _ _ (.inl (by omega)),
    rd_upd_apart _ _ _ _ _ (.inl (by omega)), show 0x7f7 + 9 + 32 = 0x820 by rfl, rd_upd_same]

/-- **`absorb`** with source and length that read below the state. -/
theorem absorb_run {src len : EvmStmt} {p bb : Nat} (hs : Pure cd G src p) (hl : Pure cd G len bb)
    (hb : bb < 2 ^ 16) :
    prun cd (absorbS src len) (G, []) = some (upd (upd G 0x820 (cd.sliceD p bb 0)) 0x800
      (word (Bytes.keccak (rd G 0x7f7 9 ++ rd G 0x800 32 ++ cd.sliceD p bb 0)).toNat), []) := by
  have e1 := hl G fun _ _ => rfl
  have e2 : prun cd src (G, [bb]) = some (G, [p, bb]) :=
    Dreggference.Evm.P3AirRead.prun_extend cd [bb] src (hs G fun _ _ => rfl)
  have e3 : prun cd len (upd G 0x820 (cd.sliceD p bb 0), [9]) =
      some (upd G 0x820 (cd.sliceD p bb 0), [bb, 9]) :=
    Dreggference.Evm.P3AirRead.prun_extend cd [9] len
      (hl _ fun q hq => P3OrdinaryRun.upd_apart _ _ _ (.inl (by omega)))
  simp only [absorbS, EvmDsl.calldataCopy, EvmDsl.eKeccakMem, EvmDsl.eAdd, EvmDsl.binOp, EvmDsl.seqList,
    put, EvmDsl.mstore, c, state, prun, e1, e2, e3, Option.bind_some, prun_pushNat, pstep_add, pstep_cdcopy,
    pstep_keccak, P3OrdinaryProg.pstep_mstore, small_mod (show 0x820 < 2 ^ 64 by decide),
    small_mod (show 0x800 < 2 ^ 64 by decide), small_mod (show 32 < 2 ^ 64 by decide),
    small_mod (show 9 < 2 ^ 64 by decide), small_mod (show 0x7f7 < 2 ^ 64 by decide)]
  rw [small_mod (show 32 + bb < 2 ^ 64 by omega), small_mod (show 32 + bb + 9 < 2 ^ 64 by omega)]
  rw [show 32 + bb + 9 = 9 + 32 + (cd.sliceD p bb 0).length by rw [sliceD_length]; omega, rd_absorb]

theorem digest_run :
    prun cd digestS (G, []) =
      some (upd G 0x800 (word (Bytes.keccak (rd G 0x7f7 9 ++ rd G 0x800 32)).toNat), []) := by
  simp only [digestS, EvmDsl.eKeccakMem, EvmDsl.eAdd, EvmDsl.binOp, EvmDsl.seqList, put, EvmDsl.mstore, c,
    state, prun, Option.bind_some, prun_pushNat, pstep_add, pstep_keccak, P3OrdinaryProg.pstep_mstore,
    small_mod (show 0x800 < 2 ^ 64 by decide), small_mod (show 32 < 2 ^ 64 by decide),
    small_mod (show 9 < 2 ^ 64 by decide), small_mod (show 0x7f7 < 2 ^ 64 by decide),
    small_mod (show 32 + 9 < 2 ^ 64 by decide)]
  rw [show (32 : Nat) + 9 = 9 + 32 from rfl, rd_split]

/-- `readPacked` over the byte tables, of the word its source pushes. -/
theorem readPacked_run {x : EvmStmt} {v : Nat} (hs : prun cd x (G, []) = some (G, [v])) :
    prun cd (P3Wide.readPacked 0x2400 3 x) (G, []) = some (G, [readV 0x2400 G v]) := by
  open Dreggference.Evm.P3WideRead in
  have c0 := fun x => chunk0_run (T := 0x2400) (by decide) cd G x
  have c1 := fun x t => chunk_run (T := 0x2400) (by decide) cd G x 1 t (by decide) (by decide)
  have c2 := fun x t => chunk_run (T := 0x2400) (by decide) cd G x 2 t (by decide) (by decide)
  rw [show P3Wide.readPacked 0x2400 3 x = EvmDsl.seqList ([x] ++ (List.range 3).flatMap
      (P3WideRead.chunkL 0x2400) ++ [P3WideRead.opS 0x90, P3WideRead.opS 0x50]) from rfl,
    P3WideRead.prun_seqList,
    show (List.range 3).flatMap (P3WideRead.chunkL 0x2400) = P3WideRead.chunkL 0x2400 0 ++
      (P3WideRead.chunkL 0x2400 1 ++ P3WideRead.chunkL 0x2400 2) by simp [List.range_succ]]
  generalize P3WideRead.chunkL 0x2400 0 = C0 at c0 ⊢
  generalize P3WideRead.chunkL 0x2400 1 = C1 at c1 ⊢
  generalize P3WideRead.chunkL 0x2400 2 = C2 at c2 ⊢
  have hc : [x].foldlM (fun σ s => prun cd s σ) (G, []) = some (G, [v]) := by
    show (prun cd _ (G, [])).bind (fun b => some b) = _
    rw [hs]; rfl
  refine P3WideRead.fold_app (P3WideRead.fold_app hc (P3WideRead.fold_app (c0 _)
    (P3WideRead.fold_app (c1 _ _) (c2 _ _)))) ?_
  simp only [List.foldlM_cons, List.foldlM_nil, P3WideRead.swap1_run, P3WideRead.pop_run,
    P3WideRead.bind_some', Option.pure_def, readV, Nat.reduceMul]

theorem sliceD_self (l : Bytes) : l.sliceD 0 l.length 0 = l := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l.length
  · rw [sliceD_get l l.length 0 i hi, List.getD_eq_getElem?_getD, Nat.zero_add,
      List.getElem?_eq_getElem hi, Option.getD_some]
  · rw [List.getElem?_eq_none (by rw [sliceD_length]; omega), List.getElem?_eq_none (by omega)]

/-- **The word `readMem` reads from the state** is the packed word of its challenge. -/
theorem readMem_val (hT : Rows 0x2400 G) : readV 0x2400 G (val G 0x800) = rep (chal (rd G 0x800 32)) := by
  have e : ∀ l : Bytes, l.length = 32 → Bytes.toNat l = cdw l 0 := fun l hl => by
    unfold cdw; rw [← hl, sliceD_self]
  rw [show val G 0x800 = Bytes.toNat (rd G 0x800 32) from rfl, e _ (rd_length _ _ _)]
  exact readV_eq (by decide) hT (fld_limbs _ 0)

theorem readMem_run (hT : Rows 0x2400 G) :
    prun cd (P3Wide.readMem table (c state)) (G, []) = some (G, [rep (chal (rd G 0x800 32))]) := by
  rw [← readMem_val G hT]
  exact readPacked_run cd G (by
    simp only [c, state, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some,
      P3OrdinaryProg.pstep_mload, small_mod (show 0x800 < 2 ^ 64 by decide)])

/-- **`squeeze dst`** stores the state's challenge. -/
theorem squeeze_run (hT : Rows 0x2400 G) {dst : Nat} (hd : dst < 2 ^ 64) :
    prun cd (squeeze dst) (G, []) = some (upd G dst (word (rep (chal (rd G 0x800 32)))), []) := by
  unfold squeeze put EvmDsl.mstore
  simp only [EvmDsl.seqList, prun]
  rw [readMem_run cd G hT]
  simp only [Option.bind_some, c, prun_pushNat, P3OrdinaryProg.pstep_mstore, small_mod hd]

theorem slot_run (b p : Nat) (hb : b < 2 ^ 64) (hp : p < 2 ^ 64) (st : List Nat) :
    prun cd (slot b (g p)) (G, st) = some (G, ((b + (val G p <<< 5) % 2 ^ 256) % 2 ^ 256) :: st) := by
  simp only [slot, g, c, EvmDsl.eAdd, EvmDsl.eShl, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3AirMaskTable.pstep_shl, pstep_add, small_mod hb, small_mod hp, small_mod (show 5 < 2 ^ 64 by decide)]

/-- The slot `b + 32 j` when the counter at `p` holds `j`. -/
theorem slot_val (b j : Nat) (hj : b + 32 * j < 2 ^ 64) :
    (b + (j <<< 5) % 2 ^ 256) % 2 ^ 256 = b + 32 * j := by
  rw [P3AirMaskTable.shl_mod j 5 (by omega), small_mod (by omega), Nat.mul_comm]

/-- **`mstore (slot b (g p)) v`** of a statement that pushes `x`. -/
theorem store_slot_run {X : EvmStmt} {x : Nat} (hX : prun cd X (G, []) = some (G, [x])) (b p j : Nat)
    (hp : p < 2 ^ 64) (hj : val G p = j) (hb : b + 32 * j < 2 ^ 64) :
    prun cd (EvmDsl.mstore (slot b (g p)) X) (G, []) = some (upd G (b + 32 * j) (word x), []) := by
  have e := slot_run cd G b p (by omega) hp [x]
  rw [hj, slot_val b j hb] at e
  simp only [EvmDsl.mstore, EvmDsl.seqList, prun, hX, Option.bind_some, e, P3OrdinaryProg.pstep_mstore]

/-- **`save off`** copies the state's first 24 bytes to `raw + off + 24 j`. -/
theorem save_run (off j : Nat) (hj : val G 0x400 = j) (h : 0x1300 + off + 24 * j < 2 ^ 64) :
    prun cd (save off) (G, []) = some (upd G (0x1300 + off + 24 * j) (rd G 0x800 24), []) := by
  simp only [save, raw, g, c, state, P3AirCommon.j, EvmDsl.mcopy, EvmDsl.eAdd, EvmDsl.eMul, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    pstep_add, pstep_mul, pstep_mcopy, hj, small_mod (show 0x400 < 2 ^ 64 by decide),
    small_mod (show 24 < 2 ^ 64 by decide), small_mod (show 0x800 < 2 ^ 64 by decide),
    small_mod (show 0x1300 + off < 2 ^ 64 by omega)]
  rw [show j * 24 = 24 * j from Nat.mul_comm _ _, small_mod (show 24 * j < 2 ^ 64 by omega),
    small_mod (show 0x1300 + off + 24 * j < 2 ^ 64 by omega)]

end Steps

/-! ## Memory facts -/

theorem rows_keep {G G' : Nat → UInt8} (h : Rows 0x2400 G) (hk : ∀ q, 0x2400 ≤ q → G' q = G q) :
    Rows 0x2400 G' := fun a e ha he => by
  rw [val_congr fun r r1 _ => hk r (by unfold rowA at r1; omega)]
  exact h a e ha he

/-! ## Counted loops -/

section Loop
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

open Dreggference.Evm.P3AirCommon in
/-- **A counted loop**: when zeroing the counter establishes `I 0`, `I j` holds the counter at `j`,
and a pass (the body, then `inc j 1`) takes `I j` to `I (j + 1)` for `j < n`, the loop leaves
`I n`. -/
theorem loop_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) {n : Nat} (hn : n < 2 ^ 64)
    {body : List EvmStmt} (I : Nat → (Nat → UInt8) → Prop) {M : Nat → UInt8}
    (h0 : I 0 (upd M 0x400 (word 0))) (hc : ∀ j G, I j G → val G 0x400 = j ∧ j ≤ n)
    (hb : ∀ j G, j < n → I j G → EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ I (j + 1) G') R (EvmDsl.seqList (body ++ [inc 0x400 1]))) :
    EvmHoare fns ctx rank hidden (Line w M []) (fun s => ∃ G, Line w G [] s ∧ I n G) R (loop n body) := by
  have e0 : prun ctx.calldata (put 0x400 (c 0)) (M, []) = some (upd M 0x400 (word 0), []) := by
    simp only [put, c, EvmDsl.mstore, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some,
      P3OrdinaryProg.pstep_mstore, small_mod (x := 0) (by decide), small_mod (x := 0x400) (by decide)]
  show EvmHoare _ _ _ _ _ _ _ (.seq (put 0x400 (c 0)) _)
  refine hp hR e0 ?_
  refine hoare_weaken (P := fun s => ∃ G j, Line w G [] s ∧ I j G)
    (fun s hs => ⟨_, 0, hs, h0⟩) (fun _ h => h) (fun _ h => h) ?_
  refine hoare_while hR hE (Ib := fun s => ∃ G j, Line w G [] s ∧ I j G ∧ j < n)
    (fun s t' ⟨G, j, hs, ha⟩ k e => ⟨G, j, line_stable w G [] s t' hs k e, ha⟩) ?_ ?_
  · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun j => ?_
    intro s ⟨hs, hd⟩
    have ⟨hcj, hjn⟩ := hc j G hd
    refine P3OrdinaryNibble.cond_branch hR
      (P3OrdinaryNibble.ltN_run ctx.calldata G 0x400 n (by decide) (Nat.lt_of_lt_of_le hn big))
      (fun hcd t' ht => ⟨G, j, ht, hd, ?_⟩) (fun hcd t' ht => ⟨G, ht, ?_⟩) s hs
    · rw [hcj] at hcd
      exact Classical.byContradiction fun hn' => hcd (by rw [ite_eq_right (by omega)])
    · rw [hcj] at hcd
      have : j = n := Classical.byContradiction fun hn' => by
        rw [ite_eq_left (by omega)] at hcd; exact absurd hcd (by decide)
      subst this; exact hd
  · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun j => ?_
    intro s ⟨hs, hd, hj⟩
    exact hoare_weaken (fun _ h => h) (fun t' ⟨G', ht, hg⟩ => ⟨G', j + 1, ht, hg⟩) (fun _ h => h)
      (hb j G hj hd) s hs

#assert_std_axioms fld_limbs fld_congr absorb_run digest_run readMem_val squeeze_run store_slot_run save_run
  loop_spec

end Loop

end Dreggference.Evm.P3AirTranscript
