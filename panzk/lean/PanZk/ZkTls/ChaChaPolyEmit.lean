/-! # `PanZk.ZkTls.ChaChaPolyEmit` — Single-Source Lean 4 `ChaCha20-Poly1305` Word-Spine Emitter & Soundness Proofs

Authors and machine-checks the five data-independent 64-bit word sub-circuits used by `panzk-zktls`'s
native `ChaCha20-Poly1305` word spine (`WordAndZkCo` + `IntMulZkCo` + `WiringZk`), emitting
canonical 20-byte-header CSR `WPRG` v1 binaries matching `dsig_slab::word_ops::WordSystem::from_csr_wprg_bytes`:

1. `chacha20_otk.wprog` (`chacha20OtkProg`, `chacha20Otk_sound`):
   RFC 8439 block 0 (`counter = 0`) generating the 32-byte Poly1305 one-time key `r_raw || s`
   in `164` single-entry `add32` word rows over `170` words.
2. `chacha20_enc_block.wprog` (`chacha20EncBlockProg`, `chacha20EncBlock_sound`):
   RFC 8439 encryption block (`counter >= 1`, pinned via `ctr_nonce0` trace word) enforcing
   `ct[i] ^^^ pt[i] = keystream[i]` across all `8` 64-bit lanes in `168` rows over `182` words.
3. `poly1305_step0.wprog` (`poly1305Step0Prog`, `poly1305Step0_sound`):
   First Poly1305 step (`acc_0 = 0`, `sum_0 = blk_0` pinned on `IntMulZkCo`), proving
   `prod = acc_next + (2^130 - 5) * q` with `q < 2^124`, `acc_next < 2^130` in `14` rows / `15` words.
4. `poly1305_step.wprog` (`poly1305StepProg`, `poly1305_mod1305_step_sound`):
   Data-independent Poly1305 step (`step_idx >= 1`) taking `blk[0..2]` as trace words (no data-dependent
   constants baked into constraints): 3-operand carry-save pre-addition `acc + blk + 5 * sc = sum + 2^130 * sc`
   followed by `mod (2^130 - 5)` quotient reduction in `25` rows / `29` words.
5. `poly1305_finalize.wprog` (`poly1305FinalizeProg`, `poly1305Finalize_sound`):
   Strict canonical final accumulator bound `af < 2^130 - 5` (`af + 5 < 2^130`) and RFC 8439 §2.5
   tag addition `tag = (af[0..128] + s) mod 2^128` in `10` rows / `13` words.

All theorems use standard Lean axioms only (`0 sorry`, `0 native_decide`). -/

namespace PanZk.ZkTls.ChaChaPolyEmit

set_option autoImplicit false

/-! ## 1. Extended 64-Bit `ShiftOp` (Tags `0..8`, Matching `dsig_slab::word_ops::ShiftOp`) -/

/-- Bit-level shift, rotation, or 32-bit lane rotation matching `dsig_slab::word_ops::ShiftOp`. -/
inductive ExtShiftOp where
  | id
  | sll (s : UInt8)
  | srl (s : UInt8)
  | sar (s : UInt8)
  | rotr32 (s : UInt8)
  | rotr64 (s : UInt8)
  | sll32 (s : UInt8)
  | srl32 (s : UInt8)
  | laneRot32 (srcHi dstHi : Bool) (rotr : UInt8) (sll1 : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Pack an `ExtShiftOp` into a canonical `UInt32` matching `dsig_slab::word_ops::ShiftOp::pack`. -/
def ExtShiftOp.pack : ExtShiftOp → UInt32
  | .id => (0 : UInt32)
  | .sll s => (1 : UInt32) ||| (s.toUInt32 <<< 8)
  | .srl s => (2 : UInt32) ||| (s.toUInt32 <<< 8)
  | .sar s => (3 : UInt32) ||| (s.toUInt32 <<< 8)
  | .rotr32 s => (4 : UInt32) ||| (s.toUInt32 <<< 8)
  | .rotr64 s => (5 : UInt32) ||| (s.toUInt32 <<< 8)
  | .sll32 s => (6 : UInt32) ||| (s.toUInt32 <<< 8)
  | .srl32 s => (7 : UInt32) ||| (s.toUInt32 <<< 8)
  | .laneRot32 srcHi dstHi rotr sll1 =>
    let flags : UInt32 :=
      (if srcHi then (1 : UInt32) else 0) |||
      (if dstHi then (2 : UInt32) else 0) |||
      (if sll1 then (4 : UInt32) else 0)
    (8 : UInt32) ||| (rotr.toUInt32 <<< 8) ||| (flags <<< 16)

/-- Unpack a canonical `UInt32` matching `dsig_slab::word_ops::ShiftOp::unpack`. -/
def ExtShiftOp.unpack (bits : UInt32) : Option ExtShiftOp :=
  let tag := bits &&& (0xFF : UInt32)
  let arg := ((bits >>> 8) &&& (0xFF : UInt32)).toUInt8
  let hi := bits >>> 16
  if tag == 0 then
    if bits == 0 then some .id else none
  else if tag == 1 then
    if hi == 0 then some (.sll arg) else none
  else if tag == 2 then
    if hi == 0 then some (.srl arg) else none
  else if tag == 3 then
    if hi == 0 then some (.sar arg) else none
  else if tag == 4 then
    if hi == 0 then some (.rotr32 arg) else none
  else if tag == 5 then
    if hi == 0 then some (.rotr64 arg) else none
  else if tag == 6 then
    if hi == 0 then some (.sll32 arg) else none
  else if tag == 7 then
    if hi == 0 then some (.srl32 arg) else none
  else if tag == 8 then
    if hi < 8 then
      some (.laneRot32 ((hi &&& 1) != 0) ((hi &&& 2) != 0) arg ((hi &&& 4) != 0))
    else none
  else none

/-- Extract the low or high 32-bit lane of a 64-bit word. -/
def getLane32 (hi : Bool) (x : BitVec 64) : BitVec 32 :=
  if hi then BitVec.extractLsb' 32 32 x else BitVec.extractLsb' 0 32 x

/-- Place a 32-bit lane into the low or high half of a 64-bit word (zeroing the other half). -/
def putLane32 (hi : Bool) (lane : BitVec 32) : BitVec 64 :=
  if hi then lane ++ 0#32 else 0#32 ++ lane

/-- Evaluate an `ExtShiftOp` on a 64-bit word, matching `dsig_slab::word_ops::ShiftOp::apply`. -/
def ExtShiftOp.eval (op : ExtShiftOp) (x : BitVec 64) : BitVec 64 :=
  match op with
  | .id => x
  | .sll s => if s.toNat ≥ 64 then 0#64 else x <<< s.toNat
  | .srl s => if s.toNat ≥ 64 then 0#64 else x >>> s.toNat
  | .sar s => x.sshiftRight (min s.toNat 63)
  | .rotr32 s =>
    let r := s.toNat % 32
    let lo := (BitVec.extractLsb' 0 32 x).rotateRight r
    let hi := (BitVec.extractLsb' 32 32 x).rotateRight r
    hi ++ lo
  | .rotr64 s => x.rotateRight (s.toNat % 64)
  | .sll32 s =>
    if s.toNat ≥ 32 then 0#64
    else
      let lo := (BitVec.extractLsb' 0 32 x) <<< s.toNat
      let hi := (BitVec.extractLsb' 32 32 x) <<< s.toNat
      hi ++ lo
  | .srl32 s =>
    if s.toNat ≥ 32 then 0#64
    else
      let lo := (BitVec.extractLsb' 0 32 x) >>> s.toNat
      let hi := (BitVec.extractLsb' 32 32 x) >>> s.toNat
      hi ++ lo
  | .laneRot32 srcHi dstHi rotr sll1 =>
    let lane0 := (getLane32 srcHi x).rotateRight (rotr.toNat % 32)
    let lane1 := if sll1 then lane0 <<< 1 else lane0
    putLane32 dstHi lane1

/-- Parallel 32-bit left shift by 1 (`ShiftOp::Sll32(1)`). -/
def sll32One (x : BitVec 64) : BitVec 64 :=
  (ExtShiftOp.sll32 1).eval x

/-- Parallel 32-bit right rotation by `r % 32` (`ShiftOp::Rotr32(r)`). -/
def rotr32BV (r : Nat) (x : BitVec 64) : BitVec 64 :=
  let lo := (BitVec.extractLsb' 0 32 x).rotateRight (r % 32)
  let hi := (BitVec.extractLsb' 32 32 x).rotateRight (r % 32)
  hi ++ lo

/-- Move one 32-bit lane `fromHi` of `x` into destination lane `toHi` (zeroing the other lane). -/
def laneMoveBV (fromHi toHi : Bool) (x : BitVec 64) : BitVec 64 :=
  putLane32 toHi (getLane32 fromHi x)

/-- Parallel 32-bit wrapping addition on a 64-bit packed lane pair. -/
def add32Pair (a b : BitVec 64) : BitVec 64 :=
  let lo := BitVec.extractLsb' 0 32 a + BitVec.extractLsb' 0 32 b
  let hi := BitVec.extractLsb' 32 32 a + BitVec.extractLsb' 32 32 b
  hi ++ lo

/-! ## 2. Basic BitVec & 32-Bit Lane Algebra -/

private theorem eval_sll_lt (s : UInt8) (n : Nat) (heq : s.toNat = n) (hlt : n < 64) (x : BitVec 64) :
    (ExtShiftOp.sll s).eval x = x <<< n := by
  simp only [ExtShiftOp.eval, heq, show ¬ (n ≥ 64) by omega, ↓reduceIte]

private theorem eval_srl_lt (s : UInt8) (n : Nat) (heq : s.toNat = n) (hlt : n < 64) (x : BitVec 64) :
    (ExtShiftOp.srl s).eval x = x >>> n := by
  simp only [ExtShiftOp.eval, heq, show ¬ (n ≥ 64) by omega, ↓reduceIte]

private theorem bitvec_xor_eq_zero_iff {n : Nat} (a b : BitVec n) : a ^^^ b = 0#n ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hi := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at hi ⊢
  · intro h; subst h; exact BitVec.xor_self

private theorem xor_cancel_left (a b : BitVec 64) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem xor_swap_left (a b c : BitVec 64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

private theorem xor_four (a b c d : BitVec 64) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

private theorem getLsbD_append32 (hi lo : BitVec 32) (i : Nat) :
    (hi ++ lo).getLsbD i = if i < 32 then lo.getLsbD i else hi.getLsbD (i - 32) := by
  rw [BitVec.getLsbD_append]

private theorem append32_xor (h1 l1 h2 l2 : BitVec 32) :
    (h1 ++ l1) ^^^ (h2 ++ l2) = (h1 ^^^ h2) ++ (l1 ^^^ l2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, getLsbD_append32]
  split <;> rfl

private theorem extractLsb'_0_32_append (hi lo : BitVec 32) :
    BitVec.extractLsb' 0 32 (hi ++ lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi32
  simp only [BitVec.getLsbD_extractLsb', hi32, decide_true, Bool.true_and, Nat.zero_add]
  rw [getLsbD_append32]
  simp [hi32]

private theorem extractLsb'_32_32_append (hi lo : BitVec 32) :
    BitVec.extractLsb' 32 32 (hi ++ lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi32
  simp only [BitVec.getLsbD_extractLsb', hi32, decide_true, Bool.true_and]
  rw [getLsbD_append32]
  have h1 : ¬ (32 + i < 32) := by omega
  have h2 : 32 + i - 32 = i := by omega
  simp [h1, h2]

private theorem extractLsb'_xor (s w : Nat) (x y : BitVec 64) :
    BitVec.extractLsb' s w (x ^^^ y) = BitVec.extractLsb' s w x ^^^ BitVec.extractLsb' s w y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]

private theorem rotateRight32_getLsbD (x : BitVec 32) (r i : Nat) (hi : i < 32) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((r + i) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < 32 - r % 32
  · simp only [h, ↓reduceIte]
    have hlt : r % 32 + i < 32 := by omega
    have hmod : (r + i) % 32 = r % 32 + i := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : i < 32), Nat.mod_eq_of_lt hlt]
    rw [hmod, BitVec.getLsbD_eq_getElem hlt]
  · simp only [h, ↓reduceIte]
    have hlt : i - (32 - r % 32) < 32 := by omega
    have hmod : (r + i) % 32 = i - (32 - r % 32) := by
      have h1 : r % 32 + i = 32 + (i - (32 - r % 32)) := by omega
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : i < 32), h1, Nat.add_mod_left,
        Nat.mod_eq_of_lt hlt]
    rw [hmod, BitVec.getLsbD_eq_getElem hlt]

private theorem rotateRight32_xor (x y : BitVec 32) (r : Nat) :
    (x ^^^ y).rotateRight r = x.rotateRight r ^^^ y.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, rotateRight32_getLsbD _ r i hi, rotateRight32_getLsbD _ r i hi,
    rotateRight32_getLsbD _ r i hi, BitVec.getLsbD_xor]

private theorem rotateRight32_rotateRight32 (x : BitVec 32) (r1 r2 : Nat) :
    (x.rotateRight r1).rotateRight r2 = x.rotateRight ((r1 + r2) % 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmod1 : (r2 + i) % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [rotateRight32_getLsbD _ r2 i hi, rotateRight32_getLsbD _ r1 _ hmod1,
    rotateRight32_getLsbD _ _ i hi]
  congr 1
  have h1 : (r1 + (r2 + i) % 32) % 32 = (r1 + (r2 + i)) % 32 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : ((r1 + r2) % 32 + i) % 32 = ((r1 + r2) + i) % 32 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2, Nat.add_assoc]

private theorem rotateRight32_zero (r : Nat) : (0#32 : BitVec 32).rotateRight r = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotateRight32_getLsbD _ r i hi, BitVec.getLsbD_zero, BitVec.getLsbD_zero]

private theorem shiftLeft32_xor (x y : BitVec 32) (s : Nat) :
    (x ^^^ y) <<< s = (x <<< s) ^^^ (y <<< s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases h : i < s <;> simp [h]

private theorem getLane32_xor (hi : Bool) (x y : BitVec 64) :
    getLane32 hi (x ^^^ y) = getLane32 hi x ^^^ getLane32 hi y := by
  cases hi <;> simp [getLane32, extractLsb'_xor]

private theorem putLane32_xor (hi : Bool) (x y : BitVec 32) :
    putLane32 hi (x ^^^ y) = putLane32 hi x ^^^ putLane32 hi y := by
  cases hi
  · simp only [putLane32, Bool.false_eq_true, ↓reduceIte, append32_xor, BitVec.xor_self]
  · simp only [putLane32, ↓reduceIte, append32_xor, BitVec.xor_self]

private theorem getLane32_putLane32_eq (hi : Bool) (x : BitVec 32) :
    getLane32 hi (putLane32 hi x) = x := by
  cases hi
  · simp only [getLane32, putLane32, Bool.false_eq_true, ↓reduceIte, extractLsb'_0_32_append]
  · simp only [getLane32, putLane32, ↓reduceIte, extractLsb'_32_32_append]

private theorem getLane32_putLane32_ne {h1 h2 : Bool} (hne : h1 ≠ h2) (x : BitVec 32) :
    getLane32 h1 (putLane32 h2 x) = 0#32 := by
  cases h1 <;> cases h2
  · exact absurd rfl hne
  · simp only [getLane32, putLane32, Bool.false_eq_true, ↓reduceIte, extractLsb'_0_32_append]
  · simp only [getLane32, putLane32, Bool.false_eq_true, ↓reduceIte, extractLsb'_32_32_append]
  · exact absurd rfl hne

private theorem putLane32_zero (hi : Bool) : putLane32 hi 0#32 = 0#64 := by
  cases hi <;> decide

private theorem rotr32BV_xor (r : Nat) (x y : BitVec 64) :
    rotr32BV r (x ^^^ y) = rotr32BV r x ^^^ rotr32BV r y := by
  simp only [rotr32BV, extractLsb'_xor, rotateRight32_xor, append32_xor]

private theorem rotr32BV_zero (r : Nat) : rotr32BV r 0#64 = 0#64 := by
  simp only [rotr32BV]
  have h0 : BitVec.extractLsb' 0 32 0#64 = 0#32 := by decide
  have h1 : BitVec.extractLsb' 32 32 0#64 = 0#32 := by decide
  rw [h0, h1, rotateRight32_zero]
  decide

private theorem sll32One_eq (x : BitVec 64) :
    sll32One x = (BitVec.extractLsb' 32 32 x <<< 1) ++ (BitVec.extractLsb' 0 32 x <<< 1) := by
  simp only [sll32One, ExtShiftOp.eval, show (1 : UInt8).toNat = 1 by rfl,
    show ¬ (1 ≥ 32) by decide, ↓reduceIte]

private theorem sll32One_xor (x y : BitVec 64) :
    sll32One (x ^^^ y) = sll32One x ^^^ sll32One y := by
  simp only [sll32One_eq, extractLsb'_xor, shiftLeft32_xor, append32_xor]

private theorem laneMoveBV_xor (fromHi toHi : Bool) (x y : BitVec 64) :
    laneMoveBV fromHi toHi (x ^^^ y) = laneMoveBV fromHi toHi x ^^^ laneMoveBV fromHi toHi y := by
  simp only [laneMoveBV, getLane32_xor, putLane32_xor]

private theorem rotr32BV_eq_eval (r : UInt8) (x : BitVec 64) :
    (ExtShiftOp.rotr32 r).eval x = rotr32BV r.toNat x := rfl

private theorem rotr32BV_rotr32BV (r1 r2 : UInt8) (x : BitVec 64) :
    rotr32BV r2.toNat (rotr32BV r1.toNat x) =
      (ExtShiftOp.rotr32 (UInt8.ofNat ((r1.toNat + r2.toNat) % 32))).eval x := by
  simp only [rotr32BV, ExtShiftOp.eval, extractLsb'_0_32_append, extractLsb'_32_32_append,
    rotateRight32_rotateRight32]
  have hmod : (UInt8.ofNat ((r1.toNat + r2.toNat) % 32)).toNat % 32 = (r1.toNat + r2.toNat) % 32 := by
    have hlt : (r1.toNat + r2.toNat) % 32 < 32 := Nat.mod_lt _ (by decide)
    simp [Nat.mod_eq_of_lt (by omega : (r1.toNat + r2.toNat) % 32 < 256), Nat.mod_eq_of_lt hlt]
  have hinner : (r1.toNat % 32 + r2.toNat % 32) % 32 = (r1.toNat + r2.toNat) % 32 := by
    rw [← Nat.add_mod]
  rw [hinner, hmod]

private theorem rotr32BV_laneRot32 (srcHi dstHi : Bool) (rotr r : UInt8) (x : BitVec 64) :
    rotr32BV r.toNat ((ExtShiftOp.laneRot32 srcHi dstHi rotr false).eval x) =
      (ExtShiftOp.laneRot32 srcHi dstHi (UInt8.ofNat ((rotr.toNat + r.toNat) % 32)) false).eval x := by
  have hmod : (UInt8.ofNat ((rotr.toNat + r.toNat) % 32)).toNat % 32 = (rotr.toNat + r.toNat) % 32 := by
    have hlt : (rotr.toNat + r.toNat) % 32 < 32 := Nat.mod_lt _ (by decide)
    simp [Nat.mod_eq_of_lt (by omega : (rotr.toNat + r.toNat) % 32 < 256), Nat.mod_eq_of_lt hlt]
  have hinner : (rotr.toNat % 32 + r.toNat % 32) % 32 = (rotr.toNat + r.toNat) % 32 := by
    rw [← Nat.add_mod]
  cases dstHi
  · simp only [rotr32BV, ExtShiftOp.eval, putLane32, Bool.false_eq_true, ↓reduceIte,
      extractLsb'_0_32_append, extractLsb'_32_32_append, rotateRight32_zero,
      rotateRight32_rotateRight32, hinner, hmod]
  · simp only [rotr32BV, ExtShiftOp.eval, putLane32, Bool.false_eq_true, ↓reduceIte,
      extractLsb'_0_32_append, extractLsb'_32_32_append, rotateRight32_zero,
      rotateRight32_rotateRight32, hinner, hmod]

private theorem sll32One_rotr32 (k : UInt8) (x : BitVec 64) :
    sll32One ((ExtShiftOp.rotr32 k).eval x) =
      (ExtShiftOp.laneRot32 false false k true).eval x ^^^
      (ExtShiftOp.laneRot32 true true k true).eval x := by
  simp only [sll32One_eq, ExtShiftOp.eval, getLane32, putLane32, Bool.false_eq_true, ↓reduceIte,
    extractLsb'_0_32_append, extractLsb'_32_32_append, append32_xor, BitVec.zero_xor, BitVec.xor_zero]

private theorem sll32One_laneRot32 (srcHi dstHi : Bool) (rotr : UInt8) (x : BitVec 64) :
    sll32One ((ExtShiftOp.laneRot32 srcHi dstHi rotr false).eval x) =
      (ExtShiftOp.laneRot32 srcHi dstHi rotr true).eval x := by
  have hz : (0#32 : BitVec 32) <<< 1 = 0#32 := by decide
  cases dstHi
  · simp only [sll32One_eq, ExtShiftOp.eval, putLane32, Bool.false_eq_true, ↓reduceIte,
      extractLsb'_0_32_append, extractLsb'_32_32_append, hz]
  · simp only [sll32One_eq, ExtShiftOp.eval, putLane32, Bool.false_eq_true, ↓reduceIte,
      extractLsb'_0_32_append, extractLsb'_32_32_append, hz]

private theorem laneMoveBV_id (fromHi toHi : Bool) (x : BitVec 64) :
    laneMoveBV fromHi toHi x = (ExtShiftOp.laneRot32 fromHi toHi 0 false).eval x := by
  have hrot0 : ∀ v : BitVec 32, v.rotateRight 0 = v := by
    intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rotateRight32_getLsbD v 0 i hi, Nat.zero_add, Nat.mod_eq_of_lt hi]
  simp only [laneMoveBV, ExtShiftOp.eval, show (0 : UInt8).toNat % 32 = 0 by decide, hrot0,
    Bool.false_eq_true, ↓reduceIte]

private theorem laneMoveBV_rotr32 (fromHi toHi : Bool) (k : UInt8) (x : BitVec 64) :
    laneMoveBV fromHi toHi ((ExtShiftOp.rotr32 k).eval x) =
      (ExtShiftOp.laneRot32 fromHi toHi k false).eval x := by
  cases fromHi
  · simp only [laneMoveBV, getLane32, ExtShiftOp.eval, Bool.false_eq_true, ↓reduceIte,
      extractLsb'_0_32_append]
  · simp only [laneMoveBV, getLane32, ExtShiftOp.eval, ↓reduceIte, Bool.false_eq_true,
      extractLsb'_32_32_append]

private theorem laneMoveBV_laneRot32 (fromHi toHi srcHi dstHi : Bool) (rotr : UInt8) (x : BitVec 64) :
    laneMoveBV fromHi toHi ((ExtShiftOp.laneRot32 srcHi dstHi rotr false).eval x) =
      if dstHi = fromHi then (ExtShiftOp.laneRot32 srcHi toHi rotr false).eval x else 0#64 := by
  by_cases h : dstHi = fromHi
  · subst h
    simp only [laneMoveBV, ExtShiftOp.eval, Bool.false_eq_true, ↓reduceIte, getLane32_putLane32_eq]
  · simp only [laneMoveBV, ExtShiftOp.eval, Bool.false_eq_true, ↓reduceIte, h,
      getLane32_putLane32_ne (Ne.symm h), putLane32_zero]

/-! ## 3. Word Linear Forms, Rows, Programs, and Canonical CSR `WPRG` v1 Codec -/

/-- `GF(2)`-linear combination of shifted 64-bit witness words plus a 64-bit constant. -/
structure WordLin where
  constWord : BitVec 64
  terms : List (Nat × ExtShiftOp)
  deriving DecidableEq, Repr, Inhabited

def WordLin.eval (lin : WordLin) (w : Nat → BitVec 64) : BitVec 64 :=
  lin.terms.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) lin.constWord

def WordLin.zero : WordLin := ⟨0#64, []⟩
def WordLin.const (c : BitVec 64) : WordLin := ⟨c, []⟩
def WordLin.word (idx : Nat) : WordLin := ⟨0#64, [(idx, .id)]⟩
def WordLin.shift (idx : Nat) (op : ExtShiftOp) : WordLin := ⟨0#64, [(idx, op)]⟩

def WordLin.Bounded (n : Nat) (lin : WordLin) : Prop :=
  ∀ t ∈ lin.terms, t.1 < n

/-- Toggle membership of `(wordIdx, op)` in a term list to cancel duplicates in `GF(2)`. -/
def toggleTerm (t : Nat × ExtShiftOp) : List (Nat × ExtShiftOp) → List (Nat × ExtShiftOp)
  | [] => [t]
  | u :: rest => if u = t then rest else u :: toggleTerm t rest

/-- `GF(2)` XOR of two `WordLin`s canceling identical `(wordIdx, op)` pairs. -/
def WordLin.xorC (x y : WordLin) : WordLin :=
  ⟨x.constWord ^^^ y.constWord, y.terms.foldl (fun acc t => toggleTerm t acc) x.terms⟩

/-- Canonicalize duplicate terms in a single `WordLin`. -/
def WordLin.compact (x : WordLin) : WordLin :=
  x.xorC WordLin.zero

/-- `ExtShiftOp` allowed inside symbolic ChaCha20 state linear forms. -/
def ExtShiftOp.IsLane32 : ExtShiftOp → Prop
  | .id => True
  | .rotr32 _ => True
  | .laneRot32 _ _ _ false => True
  | _ => False

def WordLin.Lane32Only (l : WordLin) : Prop :=
  ∀ t ∈ l.terms, t.2.IsLane32

/-- Apply parallel `Rotr32(r)` symbolically to a `Lane32Only` linear form. -/
def WordLin.applyRotr32 (l : WordLin) (r : UInt8) : WordLin :=
  let r' : UInt8 := UInt8.ofNat (r.toNat % 32)
  let ts := l.terms.map fun (w, op) =>
    match op with
    | .id => (w, ExtShiftOp.rotr32 r')
    | .rotr32 k => (w, ExtShiftOp.rotr32 (UInt8.ofNat ((k.toNat + r'.toNat) % 32)))
    | .laneRot32 srcHi dstHi rotr false =>
      (w, ExtShiftOp.laneRot32 srcHi dstHi (UInt8.ofNat ((rotr.toNat + r'.toNat) % 32)) false)
    | other => (w, other)
  WordLin.compact ⟨(ExtShiftOp.rotr32 r').eval l.constWord, ts⟩

/-- Apply parallel `Sll32(1)` symbolically to a `Lane32Only` linear form. -/
def WordLin.applySll32One (l : WordLin) : WordLin :=
  let ts := l.terms.flatMap fun (w, op) =>
    match op with
    | .id => [(w, ExtShiftOp.sll32 1)]
    | .rotr32 k =>
      [(w, ExtShiftOp.laneRot32 false false k true), (w, ExtShiftOp.laneRot32 true true k true)]
    | .laneRot32 srcHi dstHi rotr false =>
      [(w, ExtShiftOp.laneRot32 srcHi dstHi rotr true)]
    | other => [(w, other)]
  WordLin.compact ⟨sll32One l.constWord, ts⟩

/-- Move 32-bit lane `fromHi` to `toHi` symbolically on a `Lane32Only` linear form. -/
def WordLin.laneMove (l : WordLin) (fromHi toHi : Bool) : WordLin :=
  let ts := l.terms.flatMap fun (w, op) =>
    match op with
    | .id => [(w, ExtShiftOp.laneRot32 fromHi toHi 0 false)]
    | .rotr32 k => [(w, ExtShiftOp.laneRot32 fromHi toHi k false)]
    | .laneRot32 srcHi dstHi rotr false =>
      if dstHi = fromHi then [(w, ExtShiftOp.laneRot32 srcHi toHi rotr false)] else []
    | other => [(w, other)]
  WordLin.compact ⟨laneMoveBV fromHi toHi l.constWord, ts⟩

private def termsXor (w : Nat → BitVec 64) (ts : List (Nat × ExtShiftOp)) : BitVec 64 :=
  ts.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) 0#64

private theorem foldl_xor_acc (w : Nat → BitVec 64) :
    ∀ (ts : List (Nat × ExtShiftOp)) (acc : BitVec 64),
      ts.foldl (fun a t => a ^^^ t.2.eval (w t.1)) acc = acc ^^^ termsXor w ts
  | [], acc => by simp [termsXor]
  | t :: ts, acc => by
    simp only [List.foldl_cons, termsXor]
    rw [foldl_xor_acc w ts (acc ^^^ t.2.eval (w t.1)),
      foldl_xor_acc w ts (0#64 ^^^ t.2.eval (w t.1)),
      BitVec.zero_xor, BitVec.xor_assoc]

private theorem wordLin_eval_eq (lin : WordLin) (w : Nat → BitVec 64) :
    lin.eval w = lin.constWord ^^^ termsXor w lin.terms :=
  foldl_xor_acc w lin.terms lin.constWord

private theorem termsXor_nil (w : Nat → BitVec 64) : termsXor w [] = 0#64 := rfl

private theorem termsXor_cons (w : Nat → BitVec 64) (t : Nat × ExtShiftOp) (ts : List (Nat × ExtShiftOp)) :
    termsXor w (t :: ts) = t.2.eval (w t.1) ^^^ termsXor w ts := by
  unfold termsXor
  rw [List.foldl_cons, BitVec.zero_xor, foldl_xor_acc]
  rfl

private theorem termsXor_singleton (w : Nat → BitVec 64) (t : Nat × ExtShiftOp) :
    termsXor w [t] = t.2.eval (w t.1) := by
  rw [termsXor_cons, termsXor_nil, BitVec.xor_zero]

private theorem termsXor_pair (w : Nat → BitVec 64) (t1 t2 : Nat × ExtShiftOp) :
    termsXor w [t1, t2] = t1.2.eval (w t1.1) ^^^ t2.2.eval (w t2.1) := by
  rw [termsXor_cons, termsXor_singleton]

private theorem termsXor_append (w : Nat → BitVec 64) :
    ∀ (xs ys : List (Nat × ExtShiftOp)),
      termsXor w (xs ++ ys) = termsXor w xs ^^^ termsXor w ys
  | [], ys => by simp [termsXor]
  | x :: xs, ys => by
    rw [List.cons_append, termsXor_cons, termsXor_cons, termsXor_append w xs ys, BitVec.xor_assoc]

private theorem termsXor_toggleTerm (w : Nat → BitVec 64) (t : Nat × ExtShiftOp) :
    ∀ ts : List (Nat × ExtShiftOp),
      termsXor w (toggleTerm t ts) = t.2.eval (w t.1) ^^^ termsXor w ts
  | [] => by simp [toggleTerm, termsXor]
  | u :: rest => by
    unfold toggleTerm
    by_cases h : u = t
    · subst h
      simp only [↓reduceIte, termsXor_cons]
      exact (xor_cancel_left _ _).symm
    · simp only [h, ↓reduceIte, termsXor_cons, termsXor_toggleTerm w t rest]
      exact xor_swap_left _ _ _

private theorem termsXor_foldl_toggle (w : Nat → BitVec 64) :
    ∀ (ys xs : List (Nat × ExtShiftOp)),
      termsXor w (ys.foldl (fun acc t => toggleTerm t acc) xs) =
        termsXor w xs ^^^ termsXor w ys
  | [], xs => by simp [termsXor]
  | y :: ys, xs => by
    simp only [List.foldl_cons, termsXor_foldl_toggle w ys (toggleTerm y xs),
      termsXor_toggleTerm w y xs, termsXor_cons]
    rw [BitVec.xor_comm (y.2.eval (w y.1)) (termsXor w xs), BitVec.xor_assoc]

@[simp] theorem WordLin.eval_zero (w : Nat → BitVec 64) : WordLin.zero.eval w = 0#64 := rfl
@[simp] theorem WordLin.eval_const (c : BitVec 64) (w : Nat → BitVec 64) : (WordLin.const c).eval w = c := rfl
@[simp] theorem WordLin.eval_word (idx : Nat) (w : Nat → BitVec 64) : (WordLin.word idx).eval w = w idx := by
  simp [WordLin.word, WordLin.eval, ExtShiftOp.eval]
@[simp] theorem WordLin.eval_shift (idx : Nat) (op : ExtShiftOp) (w : Nat → BitVec 64) :
    (WordLin.shift idx op).eval w = op.eval (w idx) := by
  simp [WordLin.shift, WordLin.eval]

theorem WordLin.eval_xorC (x y : WordLin) (w : Nat → BitVec 64) :
    (x.xorC y).eval w = x.eval w ^^^ y.eval w := by
  rw [wordLin_eval_eq (x.xorC y), wordLin_eval_eq x, wordLin_eval_eq y]
  simp only [WordLin.xorC, termsXor_foldl_toggle]
  exact xor_four _ _ _ _

theorem WordLin.eval_compact (x : WordLin) (w : Nat → BitVec 64) :
    x.compact.eval w = x.eval w := by
  rw [WordLin.compact, WordLin.eval_xorC, WordLin.eval_zero, BitVec.xor_zero]

private theorem mem_toggleTerm {t u : Nat × ExtShiftOp} :
    ∀ {ts : List (Nat × ExtShiftOp)}, u ∈ toggleTerm t ts → u = t ∨ u ∈ ts
  | [], hu => by simp [toggleTerm] at hu; exact Or.inl hu
  | a :: rest, hu => by
    unfold toggleTerm at hu
    split at hu
    · exact Or.inr (List.mem_cons_of_mem a hu)
    · rcases List.mem_cons.mp hu with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · rcases mem_toggleTerm hrest with rfl | hr
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a hr)

theorem WordLin.bounded_mono {m n : Nat} (hmn : m ≤ n) {l : WordLin} (hl : l.Bounded m) :
    l.Bounded n := fun t ht => Nat.lt_of_lt_of_le (hl t ht) hmn
theorem WordLin.bounded_zero (n : Nat) : WordLin.zero.Bounded n := fun _ h => nomatch h
theorem WordLin.bounded_const (n : Nat) (c : BitVec 64) : (WordLin.const c).Bounded n := fun _ h => nomatch h
theorem WordLin.bounded_word {n idx : Nat} (h : idx < n) : (WordLin.word idx).Bounded n := by
  intro t ht; simp [WordLin.word] at ht; subst ht; exact h
theorem WordLin.bounded_shift {n idx : Nat} (op : ExtShiftOp) (h : idx < n) : (WordLin.shift idx op).Bounded n := by
  intro t ht; simp [WordLin.shift] at ht; subst ht; exact h

theorem WordLin.bounded_xorC {n : Nat} {x y : WordLin} (hx : x.Bounded n) (hy : y.Bounded n) :
    (x.xorC y).Bounded n := by
  suffices ∀ (ys xs : List (Nat × ExtShiftOp)),
      (∀ t ∈ xs, t.1 < n) → (∀ t ∈ ys, t.1 < n) →
      ∀ t ∈ ys.foldl (fun acc u => toggleTerm u acc) xs, t.1 < n from
    this y.terms x.terms hx hy
  intro ys
  induction ys with
  | nil => intro xs hxs _ t ht; exact hxs t ht
  | cons hd tl ih =>
    intro xs hxs hys t ht
    refine ih (toggleTerm hd xs) ?_ (fun u hu => hys u (List.mem_cons_of_mem hd hu)) t ht
    intro u hu
    rcases mem_toggleTerm hu with rfl | hmem
    · exact hys u List.mem_cons_self
    · exact hxs u hmem

theorem WordLin.bounded_compact {n : Nat} {x : WordLin} (hx : x.Bounded n) : x.compact.Bounded n :=
  WordLin.bounded_xorC hx (WordLin.bounded_zero n)

theorem WordLin.bounded_applyRotr32 {n : Nat} {l : WordLin} (hl : l.Bounded n) (r : UInt8) :
    (l.applyRotr32 r).Bounded n := by
  unfold WordLin.applyRotr32
  apply WordLin.bounded_compact
  intro t ht
  rcases List.mem_map.mp ht with ⟨⟨wi, op⟩, hmem, rfl⟩
  have hwi := hl (wi, op) hmem
  cases op with
  | id => exact hwi
  | rotr32 _ => exact hwi
  | laneRot32 _ _ _ sll1 => cases sll1 <;> exact hwi
  | _ => exact hwi

theorem WordLin.bounded_applySll32One {n : Nat} {l : WordLin} (hl : l.Bounded n) :
    l.applySll32One.Bounded n := by
  unfold WordLin.applySll32One
  apply WordLin.bounded_compact
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨⟨wi, op⟩, hmem, hsub⟩
  have hwi := hl (wi, op) hmem
  cases op with
  | id => simp at hsub; subst hsub; exact hwi
  | rotr32 _ =>
    simp at hsub
    rcases hsub with rfl | rfl <;> exact hwi
  | laneRot32 _ _ _ sll1 =>
    cases sll1 <;> (simp at hsub; subst hsub; exact hwi)
  | _ => simp at hsub; subst hsub; exact hwi

theorem WordLin.bounded_laneMove {n : Nat} {l : WordLin} (hl : l.Bounded n) (fromHi toHi : Bool) :
    (l.laneMove fromHi toHi).Bounded n := by
  unfold WordLin.laneMove
  apply WordLin.bounded_compact
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨⟨wi, op⟩, hmem, hsub⟩
  have hwi := hl (wi, op) hmem
  cases op with
  | id => simp at hsub; subst hsub; exact hwi
  | rotr32 _ => simp at hsub; subst hsub; exact hwi
  | laneRot32 srcHi dstHi rotr sll1 =>
    cases sll1 with
    | false =>
      simp only at hsub
      split at hsub
      · simp at hsub; subst hsub; exact hwi
      · nomatch hsub
    | true => simp at hsub; subst hsub; exact hwi
  | _ => simp at hsub; subst hsub; exact hwi

theorem WordLin.lane32Only_const (c : BitVec 64) : (WordLin.const c).Lane32Only := fun _ h => nomatch h
theorem WordLin.lane32Only_word (idx : Nat) : (WordLin.word idx).Lane32Only := by
  intro t ht; simp [WordLin.word] at ht; subst ht; trivial

theorem WordLin.lane32Only_xorC {x y : WordLin} (hx : x.Lane32Only) (hy : y.Lane32Only) :
    (x.xorC y).Lane32Only := by
  suffices ∀ (ys xs : List (Nat × ExtShiftOp)),
      (∀ t ∈ xs, t.2.IsLane32) → (∀ t ∈ ys, t.2.IsLane32) →
      ∀ t ∈ ys.foldl (fun acc u => toggleTerm u acc) xs, t.2.IsLane32 from
    this y.terms x.terms hx hy
  intro ys
  induction ys with
  | nil => intro xs hxs _ t ht; exact hxs t ht
  | cons hd tl ih =>
    intro xs hxs hys t ht
    refine ih (toggleTerm hd xs) ?_ (fun u hu => hys u (List.mem_cons_of_mem hd hu)) t ht
    intro u hu
    rcases mem_toggleTerm hu with rfl | hmem
    · exact hys u List.mem_cons_self
    · exact hxs u hmem

theorem WordLin.lane32Only_compact {x : WordLin} (hx : x.Lane32Only) : x.compact.Lane32Only :=
  WordLin.lane32Only_xorC hx (fun _ h => nomatch h)

theorem WordLin.lane32Only_applyRotr32 {l : WordLin} (hl : l.Lane32Only) (r : UInt8) :
    (l.applyRotr32 r).Lane32Only := by
  unfold WordLin.applyRotr32
  apply WordLin.lane32Only_compact
  intro t ht
  rcases List.mem_map.mp ht with ⟨⟨w, op⟩, hmem, rfl⟩
  have hop := hl (w, op) hmem
  cases op with
  | id => trivial
  | rotr32 _ => trivial
  | laneRot32 _ _ _ sll1 =>
    cases sll1 with
    | false => trivial
    | true => exact False.elim hop
  | _ => exact False.elim hop

theorem WordLin.lane32Only_laneMove {l : WordLin} (hl : l.Lane32Only) (fromHi toHi : Bool) :
    (l.laneMove fromHi toHi).Lane32Only := by
  unfold WordLin.laneMove
  apply WordLin.lane32Only_compact
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨⟨w, op⟩, hmem, hsub⟩
  have hop := hl (w, op) hmem
  cases op with
  | id => simp at hsub; subst hsub; trivial
  | rotr32 _ => simp at hsub; subst hsub; trivial
  | laneRot32 srcHi dstHi rotr sll1 =>
    cases sll1 with
    | false =>
      simp only at hsub
      split at hsub
      · simp at hsub; subst hsub; trivial
      · nomatch hsub
    | true => exact False.elim hop
  | _ => exact False.elim hop

theorem WordLin.eval_applyRotr32 {l : WordLin} (hl : l.Lane32Only) (r : UInt8) (w : Nat → BitVec 64) :
    (l.applyRotr32 r).eval w = rotr32BV r.toNat (l.eval w) := by
  let r' : UInt8 := UInt8.ofNat (r.toNat % 32)
  have hr' : r'.toNat % 32 = r.toNat % 32 := by
    have hlt : r.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
    simp [r', Nat.mod_eq_of_lt (by omega : r.toNat % 32 < 256), Nat.mod_eq_of_lt hlt]
  have hrotr_eq : ∀ x : BitVec 64, rotr32BV r'.toNat x = rotr32BV r.toNat x := by
    intro x; simp only [rotr32BV, hr']
  unfold WordLin.applyRotr32
  rw [WordLin.eval_compact, wordLin_eval_eq, wordLin_eval_eq l, rotr32BV_xor]
  rw [rotr32BV_eq_eval, hrotr_eq]
  congr 1
  suffices ∀ ts : List (Nat × ExtShiftOp), (∀ t ∈ ts, t.2.IsLane32) →
      termsXor w (ts.map fun (wi, op) =>
        match op with
        | .id => (wi, ExtShiftOp.rotr32 r')
        | .rotr32 k => (wi, ExtShiftOp.rotr32 (UInt8.ofNat ((k.toNat + r'.toNat) % 32)))
        | .laneRot32 srcHi dstHi rotr false =>
          (wi, ExtShiftOp.laneRot32 srcHi dstHi (UInt8.ofNat ((rotr.toNat + r'.toNat) % 32)) false)
        | other => (wi, other)) = rotr32BV r'.toNat (termsXor w ts) by
    rw [this l.terms hl, hrotr_eq]
  intro ts
  induction ts with
  | nil =>
    intro _
    simp only [List.map_nil, termsXor_nil, rotr32BV_zero]
  | cons hd tl ih =>
    intro hts
    rcases hd with ⟨wi, op⟩
    have hhd : op.IsLane32 := hts (wi, op) List.mem_cons_self
    have htl : ∀ t ∈ tl, t.2.IsLane32 := fun u hu => hts u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons, termsXor_cons, rotr32BV_xor, ih htl]
    congr 1
    cases op with
    | id => rfl
    | rotr32 k => exact (rotr32BV_rotr32BV k r' (w wi)).symm
    | laneRot32 srcHi dstHi rotr sll1 =>
      cases sll1 with
      | false => exact (rotr32BV_laneRot32 srcHi dstHi rotr r' (w wi)).symm
      | true => exact False.elim hhd
    | _ => exact False.elim hhd

theorem WordLin.eval_applySll32One {l : WordLin} (hl : l.Lane32Only) (w : Nat → BitVec 64) :
    l.applySll32One.eval w = sll32One (l.eval w) := by
  unfold WordLin.applySll32One
  rw [WordLin.eval_compact, wordLin_eval_eq, wordLin_eval_eq l, sll32One_xor]
  congr 1
  suffices ∀ ts : List (Nat × ExtShiftOp), (∀ t ∈ ts, t.2.IsLane32) →
      termsXor w (ts.flatMap fun (wi, op) =>
        match op with
        | .id => [(wi, ExtShiftOp.sll32 1)]
        | .rotr32 k =>
          [(wi, ExtShiftOp.laneRot32 false false k true), (wi, ExtShiftOp.laneRot32 true true k true)]
        | .laneRot32 srcHi dstHi rotr false =>
          [(wi, ExtShiftOp.laneRot32 srcHi dstHi rotr true)]
        | other => [(wi, other)]) = sll32One (termsXor w ts) from
    this l.terms hl
  intro ts
  induction ts with
  | nil =>
    intro _
    simp only [List.flatMap_nil, termsXor_nil]
    decide
  | cons hd tl ih =>
    intro hts
    rcases hd with ⟨wi, op⟩
    have hhd : op.IsLane32 := hts (wi, op) List.mem_cons_self
    have htl : ∀ t ∈ tl, t.2.IsLane32 := fun u hu => hts u (List.mem_cons_of_mem _ hu)
    simp only [List.flatMap_cons, termsXor_append, termsXor_cons, sll32One_xor, ih htl]
    congr 1
    cases op with
    | id =>
      rw [termsXor_singleton]; rfl
    | rotr32 k =>
      rw [termsXor_pair]
      exact (sll32One_rotr32 k (w wi)).symm
    | laneRot32 srcHi dstHi rotr sll1 =>
      cases sll1 with
      | false =>
        rw [termsXor_singleton]
        exact (sll32One_laneRot32 srcHi dstHi rotr (w wi)).symm
      | true => exact False.elim hhd
    | _ => exact False.elim hhd

theorem WordLin.eval_laneMove {l : WordLin} (hl : l.Lane32Only) (fromHi toHi : Bool) (w : Nat → BitVec 64) :
    (l.laneMove fromHi toHi).eval w = laneMoveBV fromHi toHi (l.eval w) := by
  unfold WordLin.laneMove
  rw [WordLin.eval_compact, wordLin_eval_eq, wordLin_eval_eq l, laneMoveBV_xor]
  congr 1
  suffices ∀ ts : List (Nat × ExtShiftOp), (∀ t ∈ ts, t.2.IsLane32) →
      termsXor w (ts.flatMap fun (wi, op) =>
        match op with
        | .id => [(wi, ExtShiftOp.laneRot32 fromHi toHi 0 false)]
        | .rotr32 k => [(wi, ExtShiftOp.laneRot32 fromHi toHi k false)]
        | .laneRot32 srcHi dstHi rotr false =>
          if dstHi = fromHi then [(wi, ExtShiftOp.laneRot32 srcHi toHi rotr false)] else []
        | other => [(wi, other)]) = laneMoveBV fromHi toHi (termsXor w ts) from
    this l.terms hl
  intro ts
  induction ts with
  | nil =>
    intro _
    simp only [List.flatMap_nil, termsXor_nil]
    cases fromHi <;> cases toHi <;> decide
  | cons hd tl ih =>
    intro hts
    rcases hd with ⟨wi, op⟩
    have hhd : op.IsLane32 := hts (wi, op) List.mem_cons_self
    have htl : ∀ t ∈ tl, t.2.IsLane32 := fun u hu => hts u (List.mem_cons_of_mem _ hu)
    simp only [List.flatMap_cons, termsXor_append, termsXor_cons, laneMoveBV_xor, ih htl]
    congr 1
    cases op with
    | id =>
      rw [termsXor_singleton]
      exact (laneMoveBV_id fromHi toHi (w wi)).symm
    | rotr32 k =>
      rw [termsXor_singleton]
      exact (laneMoveBV_rotr32 fromHi toHi k (w wi)).symm
    | laneRot32 srcHi dstHi rotr sll1 =>
      cases sll1 with
      | false =>
        dsimp only
        rw [laneMoveBV_laneRot32]
        by_cases h : dstHi = fromHi
        · simp only [h, ↓reduceIte, termsXor_singleton]
        · simp only [h, ↓reduceIte, termsXor_nil]
      | true => exact False.elim hhd
    | _ => exact False.elim hhd

/-- One 64-bit word constraint `(a.eval w &&& b.eval w) ^^^ c.eval w = 0#64`. -/
structure WordAndRow where
  a : WordLin
  b : WordLin
  c : WordLin
  deriving DecidableEq, Repr, Inhabited

def WordAndRow.Sat (r : WordAndRow) (w : Nat → BitVec 64) : Prop :=
  (r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w = 0#64

def WordAndRow.Bounded (n : Nat) (r : WordAndRow) : Prop :=
  r.a.Bounded n ∧ r.b.Bounded n ∧ r.c.Bounded n

theorem WordAndRow.bounded_mono {m n : Nat} (hmn : m ≤ n) {r : WordAndRow} (hr : r.Bounded m) :
    r.Bounded n :=
  ⟨WordLin.bounded_mono hmn hr.1, WordLin.bounded_mono hmn hr.2.1, WordLin.bounded_mono hmn hr.2.2⟩

def WordAndRow.linearZero (c : WordLin) : WordAndRow :=
  ⟨WordLin.zero, WordLin.zero, c⟩

theorem WordAndRow.sat_iff (r : WordAndRow) (w : Nat → BitVec 64) :
    r.Sat w ↔ (r.a.eval w &&& r.b.eval w) = r.c.eval w :=
  bitvec_xor_eq_zero_iff _ _

theorem WordAndRow.sat_linearZero_iff (c : WordLin) (w : Nat → BitVec 64) :
    (WordAndRow.linearZero c).Sat w ↔ c.eval w = 0#64 := by
  rw [WordAndRow.sat_iff]
  simp only [WordAndRow.linearZero, WordLin.eval_zero, BitVec.zero_and]
  exact eq_comm

/-- Flat 64-bit word constraint program (`wordCount` words, `rows` AND constraints). -/
structure WordProg where
  wordCount : Nat
  rows : List WordAndRow
  deriving DecidableEq, Repr, Inhabited

def WordProg.Sat (p : WordProg) (w : Nat → BitVec 64) : Prop :=
  ∀ r ∈ p.rows, r.Sat w

def WordProg.WF (p : WordProg) : Prop :=
  ∀ r ∈ p.rows, r.Bounded p.wordCount

/-! ### Canonical 20-Byte-Header CSR `WPRG` v1 Encoder (`dsig_slab::word_ops::WordSystem::from_csr_wprg_bytes`) -/

private def pushU32LE (buf : ByteArray) (v : UInt32) : ByteArray :=
  let b0 : UInt8 := (v &&& (0xFF : UInt32)).toUInt8
  let b1 : UInt8 := ((v >>> 8) &&& (0xFF : UInt32)).toUInt8
  let b2 : UInt8 := ((v >>> 16) &&& (0xFF : UInt32)).toUInt8
  let b3 : UInt8 := ((v >>> 24) &&& (0xFF : UInt32)).toUInt8
  (((buf.push b0).push b1).push b2).push b3

private def pushU64LE (buf : ByteArray) (w : BitVec 64) : ByteArray :=
  let v := w.toNat
  pushU32LE (pushU32LE buf (UInt32.ofNat (v % 4294967296))) (UInt32.ofNat (v / 4294967296))

/-- Encode a `WordProg` into the canonical 20-byte-header CSR `b"WPRG"` v1 binary format accepted
directly by `dsig_slab::word_ops::WordSystem::from_csr_wprg_bytes` / `WordSystem::from_bytes`. -/
def encodeCsrWprg (p : WordProg) : ByteArray :=
  let numRows := p.rows.length
  let allLins : List WordLin := p.rows.flatMap fun r => [r.a, r.b, r.c]
  let totalTerms := allLins.foldl (fun acc l => acc + l.terms.length) 0
  let buf := ByteArray.emptyWithCapacity (20 + (3 * numRows + 1) * 4 + numRows * 24 + totalTerms * 8)
  let buf := (((buf.push 0x57).push 0x50).push 0x52).push 0x47
  let buf := pushU32LE buf 1
  let buf := pushU32LE buf (UInt32.ofNat p.wordCount)
  let buf := pushU32LE buf (UInt32.ofNat numRows)
  let buf := pushU32LE buf (UInt32.ofNat totalTerms)
  let (buf, _) := allLins.foldl (fun (acc, cur) l =>
    let next := cur + l.terms.length
    (pushU32LE acc (UInt32.ofNat next), next)) (pushU32LE buf 0, 0)
  let buf := p.rows.foldl (fun acc r =>
    pushU64LE (pushU64LE (pushU64LE acc r.a.constWord) r.b.constWord) r.c.constWord) buf
  allLins.foldl (fun acc l =>
    l.terms.foldl (fun a2 (wIdx, op) =>
      pushU32LE (pushU32LE a2 (UInt32.ofNat wIdx)) op.pack) acc) buf

private theorem pack_unpack_tag_arg (tag : UInt32) (htag : tag.toNat < 256) (s : UInt8) :
    let bits : UInt32 := tag ||| (s.toUInt32 <<< 8)
    (bits &&& (0xFF : UInt32)) = tag ∧
    (((bits >>> 8) &&& (0xFF : UInt32)).toUInt8) = s ∧
    (bits >>> 16) = (0 : UInt32) := by
  have h1 : ∀ (a b : BitVec 32), a.toNat < 256 → b.toNat < 256 →
      ((a ||| (b <<< 8)) &&& 0xFF#32) = a ∧
      (((a ||| (b <<< 8)) >>> 8) &&& 0xFF#32) = b ∧
      ((a ||| (b <<< 8)) >>> 16) = 0#32 := by
    intro a b ha hb
    refine ⟨?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases h8 : i < 8
      · have hm : (0xFF#32 : BitVec 32).getLsbD i = true := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have : 0xFF / 2 ^ i % 2 = 1 := by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          simp [hi, this]
        simp [h8, hm]
      · have hm : (0xFF#32 : BitVec 32).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 256 ≤ 2 ^ i := by
            have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have : 0xFF / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        have ha0 : a.getLsbD i = false := by
          rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 256 ≤ 2 ^ i := by
            have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have : a.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        simp [hm, ha0]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft]
      by_cases h8 : i < 8
      · have hm : (0xFF#32 : BitVec 32).getLsbD i = true := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have : 0xFF / 2 ^ i % 2 = 1 := by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          simp [hi, this]
        have ha0 : a.getLsbD (8 + i) = false := by
          rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 256 ≤ 2 ^ (8 + i) := by
            have : 2 ^ 8 ≤ 2 ^ (8 + i) := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have : a.toNat / 2 ^ (8 + i) = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        have hlt32 : 8 + i < 32 := by omega
        have hge8 : ¬ (8 + i < 8) := by omega
        have hsub : 8 + i - 8 = i := by omega
        simp only [hm, ha0, hlt32, decide_true, Bool.true_and, hge8, decide_false, Bool.not_false,
          hsub, Bool.false_or, Bool.and_true]
      · have hm : (0xFF#32 : BitVec 32).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 256 ≤ 2 ^ i := by
            have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have : 0xFF / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        have hb0 : b.getLsbD i = false := by
          rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 256 ≤ 2 ^ i := by
            have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have : b.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        simp [hm, hb0]
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_zero]
      have ha0 : a.getLsbD (16 + i) = false := by
        rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 256 ≤ 2 ^ (16 + i) := by
          have : 2 ^ 8 ≤ 2 ^ (16 + i) := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        have : a.toNat / 2 ^ (16 + i) = 0 := Nat.div_eq_of_lt (by omega)
        simp [this]
      have hb0 : b.getLsbD (16 + i - 8) = false := by
        rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 256 ≤ 2 ^ (16 + i - 8) := by
          have : 2 ^ 8 ≤ 2 ^ (16 + i - 8) := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        have : b.toNat / 2 ^ (16 + i - 8) = 0 := Nat.div_eq_of_lt (by omega)
        simp [this]
      simp [ha0, hb0]
  have hs32 : s.toUInt32.toBitVec.toNat < 256 := by
    change s.toNat < 256; exact s.toBitVec.isLt
  obtain ⟨r1, r2, r3⟩ := h1 tag.toBitVec s.toUInt32.toBitVec htag hs32
  refine ⟨?_, ?_, ?_⟩
  · exact UInt32.eq_of_toBitVec_eq r1
  · apply UInt8.eq_of_toBitVec_eq
    have h2 : (((tag ||| s.toUInt32 <<< 8) >>> 8) &&& (0xFF : UInt32)) = s.toUInt32 :=
      UInt32.eq_of_toBitVec_eq r2
    rw [h2]
    apply BitVec.eq_of_toNat_eq
    change s.toNat % 256 = s.toNat
    exact Nat.mod_eq_of_lt s.toBitVec.isLt
  · exact UInt32.eq_of_toBitVec_eq r3

private theorem pack_unpack_laneRot32 (srcHi dstHi sll1 : Bool) (rotr : UInt8) :
    let flags : UInt32 :=
      (if srcHi then (1 : UInt32) else 0) |||
      (if dstHi then (2 : UInt32) else 0) |||
      (if sll1 then (4 : UInt32) else 0)
    let bits : UInt32 := (8 : UInt32) ||| (rotr.toUInt32 <<< 8) ||| (flags <<< 16)
    (bits &&& (0xFF : UInt32)) = (8 : UInt32) ∧
    (((bits >>> 8) &&& (0xFF : UInt32)).toUInt8) = rotr ∧
    (bits >>> 16) = flags := by
  have h1 : ∀ (b c : BitVec 32), b.toNat < 256 → c.toNat < 8 →
      ((8#32 ||| (b <<< 8) ||| (c <<< 16)) &&& 0xFF#32) = 8#32 ∧
      (((8#32 ||| (b <<< 8) ||| (c <<< 16)) >>> 8) &&& 0xFF#32) = b ∧
      ((8#32 ||| (b <<< 8) ||| (c <<< 16)) >>> 16) = c := by
    intro b c hb hc
    have hlt_bit : ∀ (x : BitVec 32) (k i : Nat), x.toNat < 2 ^ k → k ≤ i → x.getLsbD i = false := by
      intro x k i hx hki
      rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hki
      have : x.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
    have hff_lo : ∀ i, i < 8 → (0xFF#32 : BitVec 32).getLsbD i = true := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hff_hi : ∀ i, 8 ≤ i → (0xFF#32 : BitVec 32).getLsbD i = false :=
      fun i hi => hlt_bit 0xFF#32 8 i (by decide) hi
    refine ⟨?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases h8 : i < 8
      · simp [h8, show i < 16 by omega, hff_lo i h8]
      · simp [hff_hi i (by omega), hlt_bit 8#32 8 i (by decide) (by omega)]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      by_cases h8 : i < 8
      · have h16 : 8 + i < 16 := by omega
        have h32 : 8 + i < 32 := by omega
        have hge8 : ¬ (8 + i < 8) := by omega
        have hsub : 8 + i - 8 = i := by omega
        have h8z : (8#32 : BitVec 32).getLsbD (8 + i) = false := hlt_bit 8#32 8 (8 + i) (by decide) (by omega)
        simp only [hff_lo i h8, h8z, h16, h32, decide_true, Bool.true_and, hge8, decide_false,
          Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_or, Bool.or_false, Bool.and_true, hsub]
      · simp [hff_hi i (by omega), hlt_bit b 8 i hb (by omega)]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      have h8z := hlt_bit 8#32 8 (16 + i) (by decide) (by omega)
      have hbz := hlt_bit b 8 (16 + i - 8) hb (by omega)
      by_cases h16 : 16 + i < 32
      · have hng : ¬ (16 + i < 16) := by omega
        have hsub : 16 + i - 16 = i := by omega
        simp only [h8z, hbz, h16, decide_true, Bool.true_and, hng, decide_false, Bool.not_false,
          hsub, Bool.false_or, Bool.and_false]
      · have hcz := hlt_bit c 3 i hc (by omega)
        simp only [h8z, hbz, h16, decide_false, Bool.false_and, Bool.false_or, hcz]
  let flags : UInt32 :=
    (if srcHi then (1 : UInt32) else 0) |||
    (if dstHi then (2 : UInt32) else 0) |||
    (if sll1 then (4 : UInt32) else 0)
  have hflags_lt : flags.toBitVec.toNat < 8 := by
    cases srcHi <;> cases dstHi <;> cases sll1 <;> decide
  have hrotr_lt : rotr.toUInt32.toBitVec.toNat < 256 := by
    change rotr.toNat < 256; exact rotr.toBitVec.isLt
  obtain ⟨r1, r2, r3⟩ := h1 rotr.toUInt32.toBitVec flags.toBitVec hrotr_lt hflags_lt
  refine ⟨UInt32.eq_of_toBitVec_eq r1, ?_, UInt32.eq_of_toBitVec_eq r3⟩
  apply UInt8.eq_of_toBitVec_eq
  have h2 : ((((8 : UInt32) ||| rotr.toUInt32 <<< 8 ||| flags <<< 16) >>> 8) &&& (0xFF : UInt32)) = rotr.toUInt32 :=
    UInt32.eq_of_toBitVec_eq r2
  rw [h2]
  apply BitVec.eq_of_toNat_eq
  change rotr.toNat % 256 = rotr.toNat
  exact Nat.mod_eq_of_lt rotr.toBitVec.isLt

/-- Exact roundtrip of `ExtShiftOp.pack` / `ExtShiftOp.unpack`. -/
theorem ExtShiftOp.unpack_pack (op : ExtShiftOp) : ExtShiftOp.unpack op.pack = some op := by
  cases op with
  | id => decide
  | sll s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 1 (by decide) s
    simp only [ExtShiftOp.pack, ExtShiftOp.unpack, h1, h2, h3]; rfl
  | srl s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 2 (by decide) s
    simp only [ExtShiftOp.pack, ExtShiftOp.unpack, h1, h2, h3]; rfl
  | sar s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 3 (by decide) s
    simp only [ExtShiftOp.pack, ExtShiftOp.unpack, h1, h2, h3]; rfl
  | rotr32 s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 4 (by decide) s
    simp only [ExtShiftOp.pack, ExtShiftOp.unpack, h1, h2, h3]; rfl
  | rotr64 s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 5 (by decide) s
    simp only [ExtShiftOp.pack, ExtShiftOp.unpack, h1, h2, h3]; rfl
  | sll32 s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 6 (by decide) s
    simp only [ExtShiftOp.pack, ExtShiftOp.unpack, h1, h2, h3]; rfl
  | srl32 s =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_tag_arg 7 (by decide) s
    simp only [ExtShiftOp.pack, ExtShiftOp.unpack, h1, h2, h3]; rfl
  | laneRot32 srcHi dstHi rotr sll1 =>
    obtain ⟨h1, h2, h3⟩ := pack_unpack_laneRot32 srcHi dstHi sll1 rotr
    simp only [ExtShiftOp.pack, ExtShiftOp.unpack, h1, h2, h3]
    cases srcHi <;> cases dstHi <;> cases sll1 <;> rfl

/-! ## 4. Core Verified Arithmetic Gadgets (`add32`, `add64_carry`, `add64_carry_free_no_ovf`, `csa64`, `add64_mod`) -/

/-- Single-entry packed parallel 32-bit addition `sum = a +_32 b` with carry eliminated via
`cin = a ^^^ b ^^^ sum`:
`((b ^^^ sum) <<32 1) &&& ((a ^^^ sum) <<32 1) = ((a ^^^ b ^^^ sum) <<32 1) ^^^ (a ^^^ b ^^^ sum)`. -/
def add32SingleEntryLin (a b sum : WordLin) : WordAndRow :=
  let aXorS := a.xorC sum
  let bXorS := b.xorC sum
  let cin := (a.xorC b).xorC sum
  ⟨bXorS.applySll32One, aXorS.applySll32One, cin.applySll32One.xorC cin⟩

private theorem add32SingleEntryLin_bounded {n : Nat} {a b sum : WordLin}
    (ha : a.Bounded n) (hb : b.Bounded n) (hs : sum.Bounded n) :
    (add32SingleEntryLin a b sum).Bounded n := by
  refine ⟨WordLin.bounded_applySll32One (WordLin.bounded_xorC hb hs),
          WordLin.bounded_applySll32One (WordLin.bounded_xorC ha hs),
          WordLin.bounded_xorC
            (WordLin.bounded_applySll32One (WordLin.bounded_xorC (WordLin.bounded_xorC ha hb) hs))
            (WordLin.bounded_xorC (WordLin.bounded_xorC ha hb) hs)⟩

private theorem add32_lane_carry {x y s : BitVec 32}
    (h : (((y ^^^ s) <<< 1) &&& ((x ^^^ s) <<< 1)) ^^^
         (((x ^^^ y ^^^ s) <<< 1) ^^^ (x ^^^ y ^^^ s)) = 0#32) :
    ∀ i, i < 32 → (x.getLsbD i ^^ y.getLsbD i ^^ s.getLsbD i) = BitVec.carry i x y false := by
  have hbit : ∀ i, i < 32 →
      ((((y ^^^ s) <<< 1).getLsbD i && ((x ^^^ s) <<< 1).getLsbD i) ^^
        (((x ^^^ y ^^^ s) <<< 1).getLsbD i ^^ (x.getLsbD i ^^ y.getLsbD i ^^ s.getLsbD i))) = false := by
    intro i _
    have h0 := congrArg (fun v => v.getLsbD i) h
    simpa only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] using h0
  intro i
  induction i with
  | zero =>
    intro _
    have h0 := hbit 0 (by decide)
    simp only [BitVec.getLsbD_shiftLeft, show (0 : Nat) < 32 by decide, decide_true, Bool.true_and,
      show (0 : Nat) < 1 by decide, Bool.not_true, Bool.false_and, Bool.false_xor] at h0
    rw [BitVec.carry_zero]
    exact h0
  | succ j ih =>
    intro hj
    have h1 := hbit (j + 1) hj
    have hng : ¬ (j + 1 < 1) := by omega
    have hs1 : ((y ^^^ s) <<< 1).getLsbD (j + 1) = (y.getLsbD j ^^ s.getLsbD j) := by
      simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and, hng, decide_false,
        Bool.not_false, Nat.add_sub_cancel, BitVec.getLsbD_xor]
    have hs2 : ((x ^^^ s) <<< 1).getLsbD (j + 1) = (x.getLsbD j ^^ s.getLsbD j) := by
      simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and, hng, decide_false,
        Bool.not_false, Nat.add_sub_cancel, BitVec.getLsbD_xor]
    have hs3 : ((x ^^^ y ^^^ s) <<< 1).getLsbD (j + 1) = (x.getLsbD j ^^ y.getLsbD j ^^ s.getLsbD j) := by
      simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and, hng, decide_false,
        Bool.not_false, Nat.add_sub_cancel, BitVec.getLsbD_xor]
    rw [hs1, hs2, hs3] at h1
    rw [BitVec.carry_succ, ← ih (by omega)]
    revert h1
    cases x.getLsbD j <;> cases y.getLsbD j <;> cases s.getLsbD j <;>
      cases (x.getLsbD (j + 1) ^^ y.getLsbD (j + 1) ^^ s.getLsbD (j + 1)) <;> decide

private theorem add32_lane_sound {x y s : BitVec 32}
    (h : (((y ^^^ s) <<< 1) &&& ((x ^^^ s) <<< 1)) ^^^
         (((x ^^^ y ^^^ s) <<< 1) ^^^ (x ^^^ y ^^^ s)) = 0#32) :
    s = x + y := by
  have hc := add32_lane_carry h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hadd : (x + y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i ^^ BitVec.carry i x y false) := by
    rw [BitVec.getLsbD_add hi, Bool.xor_assoc]
  rw [hadd, ← hc i hi]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;> rfl

/-- Soundness of the single-entry parallel 32-bit addition identity:
`((b ^^^ s) <<32 1 &&& (a ^^^ s) <<32 1) ^^^ (((a ^^^ b ^^^ s) <<32 1) ^^^ (a ^^^ b ^^^ s)) = 0`
implies `s = add32Pair a b` on both 32-bit lanes simultaneously. -/
theorem add32_entry_sound {a b s : BitVec 64}
    (h : (sll32One (b ^^^ s) &&& sll32One (a ^^^ s)) ^^^
         (sll32One (a ^^^ b ^^^ s) ^^^ (a ^^^ b ^^^ s)) = 0#64) :
    s = add32Pair a b := by
  have hlo : (((BitVec.extractLsb' 0 32 b ^^^ BitVec.extractLsb' 0 32 s) <<< 1) &&&
              ((BitVec.extractLsb' 0 32 a ^^^ BitVec.extractLsb' 0 32 s) <<< 1)) ^^^
             (((BitVec.extractLsb' 0 32 a ^^^ BitVec.extractLsb' 0 32 b ^^^ BitVec.extractLsb' 0 32 s) <<< 1) ^^^
              (BitVec.extractLsb' 0 32 a ^^^ BitVec.extractLsb' 0 32 b ^^^ BitVec.extractLsb' 0 32 s)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h0 := congrArg (fun v => v.getLsbD i) h
    simp only [sll32One_eq, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      getLsbD_append32, hi, ↓reduceIte, extractLsb'_xor,
      BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add] at h0 ⊢
    exact h0
  have hhi : (((BitVec.extractLsb' 32 32 b ^^^ BitVec.extractLsb' 32 32 s) <<< 1) &&&
              ((BitVec.extractLsb' 32 32 a ^^^ BitVec.extractLsb' 32 32 s) <<< 1)) ^^^
             (((BitVec.extractLsb' 32 32 a ^^^ BitVec.extractLsb' 32 32 b ^^^ BitVec.extractLsb' 32 32 s) <<< 1) ^^^
              (BitVec.extractLsb' 32 32 a ^^^ BitVec.extractLsb' 32 32 b ^^^ BitVec.extractLsb' 32 32 s)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h0 := congrArg (fun v => v.getLsbD (32 + i)) h
    have hge : ¬ (32 + i < 32) := by omega
    have hsub : 32 + i - 32 = i := by omega
    simp only [sll32One_eq, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      getLsbD_append32, hge, ↓reduceIte, hsub, extractLsb'_xor,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and] at h0 ⊢
    exact h0
  have slo := add32_lane_sound hlo
  have shi := add32_lane_sound hhi
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  rw [add32Pair, getLsbD_append32]
  by_cases hlt : i < 32
  · simp only [hlt, ↓reduceIte]
    have h1 := congrArg (fun v => v.getLsbD i) slo
    simpa only [BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and, Nat.zero_add] using h1
  · simp only [hlt, ↓reduceIte]
    have h1 := congrArg (fun v => v.getLsbD (i - 32)) shi
    have h32 : i - 32 < 32 := by omega
    have hadd32 : 32 + (i - 32) = i := by omega
    simpa only [BitVec.getLsbD_extractLsb', h32, decide_true, Bool.true_and, hadd32] using h1

/-- Lifted `WordLin` soundness of `add32SingleEntryLin`. -/
theorem add32SingleEntryLin_sound {a b sum : WordLin}
    (ha : a.Lane32Only) (hb : b.Lane32Only) (hs : sum.Lane32Only)
    (w : Nat → BitVec 64) (hsat : (add32SingleEntryLin a b sum).Sat w) :
    sum.eval w = add32Pair (a.eval w) (b.eval w) := by
  have h1 : (b.xorC sum).Lane32Only := WordLin.lane32Only_xorC hb hs
  have h2 : (a.xorC sum).Lane32Only := WordLin.lane32Only_xorC ha hs
  have h3 : ((a.xorC b).xorC sum).Lane32Only :=
    WordLin.lane32Only_xorC (WordLin.lane32Only_xorC ha hb) hs
  simp only [WordAndRow.Sat, add32SingleEntryLin,
    WordLin.eval_applySll32One h1, WordLin.eval_applySll32One h2,
    WordLin.eval_xorC, WordLin.eval_applySll32One h3] at hsat
  exact add32_entry_sound hsat

/-! ### 64-Bit Addition Helpers (`add64CarryRows`, `add64CarryFreeNoOvfRows`, `csa64Row`, `add64ModRow`) -/

private theorem nat_mod_two_pow_succ (n k : Nat) :
    n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * (n.testBit k).toNat := by
  have h1 : n % (2 ^ k * 2) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
    have hdm1 := Nat.div_add_mod n (2 ^ k)
    have hdm2 := Nat.div_add_mod (n / 2 ^ k) 2
    have hr1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
    have hr2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hdecomp : n = (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) + (2 ^ k * 2) * (n / 2 ^ k / 2) := by
      have : 2 ^ k * (n / 2 ^ k) = (2 ^ k * 2) * (n / 2 ^ k / 2) + 2 ^ k * ((n / 2 ^ k) % 2) := by
        rw [Nat.mul_assoc, ← Nat.mul_add, hdm2]
      omega
    have hlt : n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) < 2 ^ k * 2 := by
      have : 2 ^ k * ((n / 2 ^ k) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    calc
      n % (2 ^ k * 2) =
          ((n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) + (2 ^ k * 2) * (n / 2 ^ k / 2)) % (2 ^ k * 2) :=
        congrArg (· % (2 ^ k * 2)) hdecomp
      _ = (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) % (2 ^ k * 2) := Nat.add_mul_mod_self_left _ _ _
      _ = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := Nat.mod_eq_of_lt hlt
  have h2 : (n.testBit k).toNat = (n / 2 ^ k) % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h : (n / 2 ^ k) % 2 with
    | zero => simp
    | succ m =>
      have hm : m = 0 := by omega
      subst hm; simp
  rw [Nat.pow_succ, h1, h2]

private theorem bitvec_toNat_mod_succ (x : BitVec 64) (k : Nat) :
    x.toNat % 2 ^ (k + 1) = x.toNat % 2 ^ k + 2 ^ k * (x.getLsbD k).toNat := by
  rw [← BitVec.testBit_toNat]
  exact nat_mod_two_pow_succ x.toNat k

/-- Disjoint bit-vectors satisfy `(x ^^^ y).toNat = x.toNat + y.toNat`. -/
private theorem bitvec_xor_toNat_of_and_zero {x y : BitVec 64} (h : x &&& y = 0#64) :
    (x ^^^ y).toNat = x.toNat + y.toNat := by
  have hstep : ∀ k, k ≤ 64 → (x ^^^ y).toNat % 2 ^ k = x.toNat % 2 ^ k + y.toNat % 2 ^ k := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have hih := ih (by omega)
      rw [bitvec_toNat_mod_succ (x ^^^ y) j, bitvec_toNat_mod_succ x j, bitvec_toNat_mod_succ y j]
      have hand := congrArg (fun v => v.getLsbD j) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hand
      have hbit : ((x ^^^ y).getLsbD j).toNat = (x.getLsbD j).toNat + (y.getLsbD j).toNat := by
        rw [BitVec.getLsbD_xor]
        revert hand
        cases x.getLsbD j <;> cases y.getLsbD j <;> decide
      rw [hbit, Nat.mul_add]
      omega
  have h64 := hstep 64 (Nat.le_refl 64)
  simpa only [Nat.mod_eq_of_lt (x ^^^ y).isLt, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using h64

private theorem bitvec_toNat_lt2_iff (x : BitVec 64) (hx : x.toNat < 2) :
    x.toNat = (x.getLsbD 0).toNat ∧ ∀ i, 1 ≤ i → x.getLsbD i = false := by
  constructor
  · have h0 := bitvec_toNat_mod_succ x 0
    simp only [Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.one_mul, Nat.pow_one,
      Nat.mod_eq_of_lt hx] at h0
    exact h0
  · intro i hi
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ≤ 2 ^ i := by
      have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
      simpa using this
    have hdiv : x.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]

private theorem srl63_toNat (x : BitVec 64) : (x >>> 63).toNat = (x.getLsbD 63).toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← BitVec.testBit_toNat,
    Nat.testBit_eq_decide_div_mod_eq]
  have hlt : x.toNat / 2 ^ 63 < 2 := by
    have := x.isLt
    omega
  cases h : x.toNat / 2 ^ 63 with
  | zero => simp
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; simp

private theorem srl63_lt2 (x : BitVec 64) : (x >>> 63).toNat < 2 := by
  rw [srl63_toNat]
  cases x.getLsbD 63 <;> decide

private theorem sll1_toNat_plus_srl63 (x : BitVec 64) :
    2 * x.toNat = (x <<< 1).toNat + 2 ^ 64 * (x >>> 63).toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have hdiv : x.toNat / 2 ^ 63 = (x.toNat * 2) / 2 ^ 64 := by omega
  have hdm := Nat.div_add_mod (x.toNat * 2) (2 ^ 64)
  omega

private theorem full_add_bit (xb yb cb : Bool) :
    xb.toNat + yb.toNat + cb.toNat =
      (xb ^^ yb ^^ cb).toNat + 2 * (((xb ^^ cb) && (yb ^^ cb)) ^^ cb).toNat := by
  cases xb <;> cases yb <;> cases cb <;> rfl

/-- Two-row 64-bit addition with explicit carry-out word `carryW`:
`a + b + cinBit0 = sum + 2^64 * (w carryW >>> 63)`. -/
def add64CarryRows (a b cinBit0 sum : WordLin) (carryW : Nat) : List WordAndRow :=
  let cin := (WordLin.shift carryW (.sll 1)).xorC cinBit0
  [ ⟨a.xorC cin, b.xorC cin, cin.xorC (WordLin.word carryW)⟩,
    WordAndRow.linearZero (((a.xorC b).xorC cin).xorC sum) ]

/-- Soundness of `add64CarryRows`: exact integer equation
`a.toNat + b.toNat + cinBit0.toNat = sum.toNat + 2^64 * (w carryW >>> 63).toNat`. -/
theorem add64_carry_sound {a b cinBit0 sum : WordLin} {carryW : Nat} {w : Nat → BitVec 64}
    (hcin : (cinBit0.eval w).toNat < 2)
    (hsat : ∀ r ∈ add64CarryRows a b cinBit0 sum carryW, r.Sat w) :
    (a.eval w).toNat + (b.eval w).toNat + (cinBit0.eval w).toNat =
      (sum.eval w).toNat + 2 ^ 64 * ((w carryW) >>> 63).toNat := by
  let cinLin := (WordLin.shift carryW (.sll 1)).xorC cinBit0
  have hr0 : (⟨a.xorC cinLin, b.xorC cinLin, cinLin.xorC (WordLin.word carryW)⟩ : WordAndRow).Sat w :=
    hsat _ (by simp [add64CarryRows, cinLin])
  have hr1 : (WordAndRow.linearZero (((a.xorC b).xorC cinLin).xorC sum)).Sat w :=
    hsat _ (by simp [add64CarryRows, cinLin])
  let av := a.eval w
  let bv := b.eval w
  let cv := cinBit0.eval w
  let sv := sum.eval w
  let cw := w carryW
  let cin := (cw <<< 1) ^^^ cv
  have hcin_eval : cinLin.eval w = cin := by
    simp only [cinLin, cin, cw, cv, WordLin.eval_xorC, WordLin.eval_shift,
      eval_sll_lt 1 1 rfl (by decide)]
  have h0 : ((av ^^^ cin) &&& (bv ^^^ cin)) = cin ^^^ cw := by
    rw [WordAndRow.sat_iff] at hr0
    simpa only [WordLin.eval_xorC, WordLin.eval_word, hcin_eval] using hr0
  have h1 : sv = av ^^^ bv ^^^ cin := by
    rw [WordAndRow.sat_linearZero_iff] at hr1
    have h1' : (av ^^^ bv ^^^ cin) ^^^ sv = 0#64 := by
      simpa only [WordLin.eval_xorC, hcin_eval] using hr1
    exact ((bitvec_xor_eq_zero_iff _ _).mp h1').symm
  obtain ⟨hcv0, hcvHi⟩ := bitvec_toNat_lt2_iff cv hcin
  have hcinBit0 : cin.getLsbD 0 = cv.getLsbD 0 := by
    simp [cin]
  have hcinBitSucc : ∀ i, i + 1 < 64 → cin.getLsbD (i + 1) = cw.getLsbD i := by
    intro i hi
    have hcv0i : cv.getLsbD (i + 1) = false := hcvHi (i + 1) (by omega)
    have hng : ¬ (i + 1 < 1) := by omega
    simp only [cin, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
      hng, decide_false, Bool.not_false, Nat.add_sub_cancel, hcv0i, Bool.xor_false]
  have hstep : ∀ k, k ≤ 64 →
      av.toNat % 2 ^ k + bv.toNat % 2 ^ k + cv.toNat =
        sv.toNat % 2 ^ k + 2 ^ k * (if k = 0 then (cv.getLsbD 0).toNat else (cw.getLsbD (k - 1)).toNat) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.pow_zero, Nat.mod_one, ↓reduceIte, Nat.one_mul, Nat.zero_add, hcv0]
    | succ j ih =>
      intro hj
      have hj64 : j < 64 := by omega
      have hih := ih (by omega)
      have hcin_j_nat : (cin.getLsbD j).toNat = if j = 0 then (cv.getLsbD 0).toNat else (cw.getLsbD (j - 1)).toNat := by
        cases j with
        | zero => simp only [↓reduceIte, hcinBit0]
        | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hcinBitSucc m hj64]
      have hcw_j : cw.getLsbD j = (((av.getLsbD j ^^ cin.getLsbD j) && (bv.getLsbD j ^^ cin.getLsbD j)) ^^ cin.getLsbD j) := by
        have hb := congrArg (fun v => v.getLsbD j) h0
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hb
        revert hb
        cases av.getLsbD j <;> cases bv.getLsbD j <;> cases cin.getLsbD j <;> cases cw.getLsbD j <;> decide
      have hsv_j : sv.getLsbD j = (av.getLsbD j ^^ bv.getLsbD j ^^ cin.getLsbD j) := by
        rw [h1]; simp [BitVec.getLsbD_xor]
      have hfa := full_add_bit (av.getLsbD j) (bv.getLsbD j) (cin.getLsbD j)
      rw [bitvec_toNat_mod_succ av j, bitvec_toNat_mod_succ bv j, bitvec_toNat_mod_succ sv j]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Nat.pow_succ, hsv_j, hcw_j]
      have hmul : 2 ^ j * ((av.getLsbD j).toNat + (bv.getLsbD j).toNat + (cin.getLsbD j).toNat) =
          2 ^ j * ((av.getLsbD j ^^ bv.getLsbD j ^^ cin.getLsbD j).toNat +
            2 * (((av.getLsbD j ^^ cin.getLsbD j) && (bv.getLsbD j ^^ cin.getLsbD j)) ^^ cin.getLsbD j).toNat) :=
        congrArg (2 ^ j * ·) hfa
      simp only [Nat.mul_add, ← Nat.mul_assoc] at hmul
      rw [← hcin_j_nat] at hih
      omega
  have h64 := hstep 64 (Nat.le_refl 64)
  simp only [Nat.mod_eq_of_lt av.isLt, Nat.mod_eq_of_lt bv.isLt, Nat.mod_eq_of_lt sv.isLt,
    show (64 : Nat) ≠ 0 by decide, ↓reduceIte] at h64
  rw [srl63_toNat]
  exact h64

/-- Two-row carry-free no-overflow 64-bit addition `a + b + cinBit0 = sum` (exact in `ℕ`, zero carry-out). -/
def add64CarryFreeNoOvfRows (a b cinBit0 sum kSrl1 : WordLin) : List WordAndRow :=
  let k := (a.xorC b).xorC sum
  [ ⟨b.xorC sum, a.xorC sum, k.xorC kSrl1⟩,
    ⟨k.xorC cinBit0, WordLin.const 1#64, WordLin.zero⟩ ]

/-- Soundness of `add64CarryFreeNoOvfRows`: exact no-overflow integer identity
`a.toNat + b.toNat + cinBit0.toNat = sum.toNat`. -/
theorem add64_carry_free_no_ovf_sound {a b cinBit0 sum kSrl1 : WordLin} {w : Nat → BitVec 64}
    (hcin : (cinBit0.eval w).toNat < 2)
    (hksrl : kSrl1.eval w = (a.eval w ^^^ b.eval w ^^^ sum.eval w) >>> 1)
    (hsat : ∀ r ∈ add64CarryFreeNoOvfRows a b cinBit0 sum kSrl1, r.Sat w) :
    (a.eval w).toNat + (b.eval w).toNat + (cinBit0.eval w).toNat = (sum.eval w).toNat := by
  let kLin := (a.xorC b).xorC sum
  have hr0 : (⟨b.xorC sum, a.xorC sum, kLin.xorC kSrl1⟩ : WordAndRow).Sat w :=
    hsat _ (by simp [add64CarryFreeNoOvfRows, kLin])
  have hr1 : (⟨kLin.xorC cinBit0, WordLin.const 1#64, WordLin.zero⟩ : WordAndRow).Sat w :=
    hsat _ (by simp [add64CarryFreeNoOvfRows, kLin])
  let av := a.eval w
  let bv := b.eval w
  let cv := cinBit0.eval w
  let sv := sum.eval w
  let kv := av ^^^ bv ^^^ sv
  have hk_eval : kLin.eval w = kv := by
    simp only [kLin, kv, av, bv, sv, WordLin.eval_xorC]
  have h0 : ((bv ^^^ sv) &&& (av ^^^ sv)) = kv ^^^ (kv >>> 1) := by
    rw [WordAndRow.sat_iff] at hr0
    simpa only [WordLin.eval_xorC, hk_eval, hksrl] using hr0
  have h1 : (kv ^^^ cv) &&& 1#64 = 0#64 := by
    rw [WordAndRow.sat_iff] at hr1
    simpa only [WordLin.eval_xorC, WordLin.eval_const, WordLin.eval_zero, hk_eval] using hr1
  obtain ⟨hcv0, _⟩ := bitvec_toNat_lt2_iff cv hcin
  have hk0 : kv.getLsbD 0 = cv.getLsbD 0 := by
    have hb := congrArg (fun v => v.getLsbD 0) h1
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
      show (1#64 : BitVec 64).getLsbD 0 = true by decide, Bool.and_true] at hb
    revert hb
    cases kv.getLsbD 0 <;> cases cv.getLsbD 0 <;> decide
  have hsv_bit : ∀ j, sv.getLsbD j = (av.getLsbD j ^^ bv.getLsbD j ^^ kv.getLsbD j) := by
    intro j
    have : kv.getLsbD j = (av.getLsbD j ^^ bv.getLsbD j ^^ sv.getLsbD j) := by
      simp [kv, BitVec.getLsbD_xor]
    rw [this]
    cases av.getLsbD j <;> cases bv.getLsbD j <;> cases sv.getLsbD j <;> rfl
  have hcout_bit : ∀ j, j < 64 →
      (((av.getLsbD j ^^ kv.getLsbD j) && (bv.getLsbD j ^^ kv.getLsbD j)) ^^ kv.getLsbD j) =
        (kv >>> 1).getLsbD j := by
    intro j _
    have hb := congrArg (fun v => v.getLsbD j) h0
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hb
    rw [hsv_bit j] at hb
    revert hb
    cases av.getLsbD j <;> cases bv.getLsbD j <;> cases kv.getLsbD j <;> cases (kv >>> 1).getLsbD j <;> decide
  have hstep : ∀ k, k ≤ 64 →
      av.toNat % 2 ^ k + bv.toNat % 2 ^ k + cv.toNat =
        sv.toNat % 2 ^ k + 2 ^ k * (if k < 64 then (kv.getLsbD k).toNat else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.pow_zero, Nat.mod_one, show (0 : Nat) < 64 by decide, ↓reduceIte,
        Nat.one_mul, Nat.zero_add, hcv0, hk0]
    | succ j ih =>
      intro hj
      have hj64 : j < 64 := by omega
      have hih := ih (by omega)
      simp only [hj64, ↓reduceIte] at hih
      have hfa := full_add_bit (av.getLsbD j) (bv.getLsbD j) (kv.getLsbD j)
      have hnext : (kv >>> 1).getLsbD j = if j + 1 < 64 then kv.getLsbD (j + 1) else false := by
        rw [BitVec.getLsbD_ushiftRight]
        by_cases hlt : j + 1 < 64
        · simp [hlt, Nat.add_comm]
        · have hge : 64 ≤ 1 + j := by omega
          simp only [hlt, ↓reduceIte]
          rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : kv.toNat / 2 ^ (1 + j) = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le kv.isLt (Nat.pow_le_pow_right (by decide) hge))
          simp [hdiv]
      rw [bitvec_toNat_mod_succ av j, bitvec_toNat_mod_succ bv j, bitvec_toNat_mod_succ sv j,
        Nat.pow_succ, hsv_bit j]
      have hc := hcout_bit j hj64
      rw [hnext] at hc
      have hmul : 2 ^ j * ((av.getLsbD j).toNat + (bv.getLsbD j).toNat + (kv.getLsbD j).toNat) =
          2 ^ j * ((av.getLsbD j ^^ bv.getLsbD j ^^ kv.getLsbD j).toNat +
            2 * (if j + 1 < 64 then kv.getLsbD (j + 1) else false).toNat) := by
        rw [← hc]; exact congrArg (2 ^ j * ·) hfa
      simp only [Nat.mul_add, ← Nat.mul_assoc] at hmul
      by_cases hlt : j + 1 < 64
      · simp only [hlt, ↓reduceIte] at hmul ⊢; omega
      · simp only [hlt, ↓reduceIte, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hmul ⊢; omega
  have h64 := hstep 64 (Nat.le_refl 64)
  simp only [Nat.mod_eq_of_lt av.isLt, Nat.mod_eq_of_lt bv.isLt, Nat.mod_eq_of_lt sv.isLt,
    show ¬ (64 < 64) by decide, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at h64
  exact h64

/-- Single-row 64-bit bitwise majority carry-save row: `w pcW = maj(a, b, m)`. -/
def csa64Row (a b m : WordLin) (pcW : Nat) : WordAndRow :=
  ⟨a.xorC m, b.xorC m, m.xorC (WordLin.word pcW)⟩

/-- Soundness of `csa64Row`: exact 3-operand carry-save identity in `ℕ`:
`a.toNat + b.toNat + m.toNat = (a ^^^ b ^^^ m).toNat + (pc <<< 1).toNat + 2^64 * (pc >>> 63).toNat`. -/
theorem csa64_sound {a b m : WordLin} {pcW : Nat} {w : Nat → BitVec 64}
    (hsat : (csa64Row a b m pcW).Sat w) :
    (a.eval w).toNat + (b.eval w).toNat + (m.eval w).toNat =
      (a.eval w ^^^ b.eval w ^^^ m.eval w).toNat +
      ((w pcW) <<< 1).toNat + 2 ^ 64 * ((w pcW) >>> 63).toNat := by
  let av := a.eval w
  let bv := b.eval w
  let mv := m.eval w
  let pc := w pcW
  let ps := av ^^^ bv ^^^ mv
  have hpc : pc = ((av ^^^ mv) &&& (bv ^^^ mv)) ^^^ mv := by
    rw [WordAndRow.sat_iff] at hsat
    simp only [csa64Row, WordLin.eval_xorC, WordLin.eval_word] at hsat
    have h' : ((av ^^^ mv) &&& (bv ^^^ mv)) = mv ^^^ pc := hsat
    rw [← xor_cancel_left mv pc, ← h', BitVec.xor_comm]
  have hsum : ∀ k, k ≤ 64 →
      av.toNat % 2 ^ k + bv.toNat % 2 ^ k + mv.toNat % 2 ^ k =
        ps.toNat % 2 ^ k + 2 * (pc.toNat % 2 ^ k) := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have hih := ih (by omega)
      rw [bitvec_toNat_mod_succ av j, bitvec_toNat_mod_succ bv j, bitvec_toNat_mod_succ mv j,
        bitvec_toNat_mod_succ ps j, bitvec_toNat_mod_succ pc j]
      have hps_j : ps.getLsbD j = (av.getLsbD j ^^ bv.getLsbD j ^^ mv.getLsbD j) := by
        simp [ps, BitVec.getLsbD_xor]
      have hpc_j : pc.getLsbD j = (((av.getLsbD j ^^ mv.getLsbD j) && (bv.getLsbD j ^^ mv.getLsbD j)) ^^ mv.getLsbD j) := by
        rw [hpc]; simp [BitVec.getLsbD_xor, BitVec.getLsbD_and]
      have hfa := full_add_bit (av.getLsbD j) (bv.getLsbD j) (mv.getLsbD j)
      have hmul : 2 ^ j * ((av.getLsbD j).toNat + (bv.getLsbD j).toNat + (mv.getLsbD j).toNat) =
          2 ^ j * ((ps.getLsbD j).toNat + 2 * (pc.getLsbD j).toNat) := by
        rw [hps_j, hpc_j]; exact congrArg (2 ^ j * ·) hfa
      simp only [Nat.mul_add] at hmul
      have h2mul : 2 ^ j * (2 * (pc.getLsbD j).toNat) = 2 * (2 ^ j * (pc.getLsbD j).toNat) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
      rw [h2mul] at hmul
      omega
  have h64 := hsum 64 (Nat.le_refl 64)
  simp only [Nat.mod_eq_of_lt av.isLt, Nat.mod_eq_of_lt bv.isLt, Nat.mod_eq_of_lt mv.isLt,
    Nat.mod_eq_of_lt ps.isLt, Nat.mod_eq_of_lt pc.isLt] at h64
  rw [h64, sll1_toNat_plus_srl63 pc, Nat.add_assoc]

/-- Single-row 64-bit wrapping addition `w sumW = (w aW + w bW + cinBit0) mod 2^64` (zero carry word). -/
def add64ModRow (aW bW : Nat) (cinBit0 : WordLin) (sumW : Nat) : WordAndRow :=
  let aSll := WordLin.shift aW (.sll 1)
  let bSll := WordLin.shift bW (.sll 1)
  let sSll := WordLin.shift sumW (.sll 1)
  let k := ((WordLin.word aW).xorC (WordLin.word bW)).xorC (WordLin.word sumW)
  let kSll := (aSll.xorC bSll).xorC sSll
  ⟨bSll.xorC sSll, aSll.xorC sSll, (kSll.xorC k).xorC cinBit0⟩

/-- Soundness of `add64ModRow`: `(w sumW).toNat = ((w aW).toNat + (w bW).toNat + (cinBit0.eval w).toNat) % 2^64`. -/
theorem add64_mod_sound {aW bW sumW : Nat} {cinBit0 : WordLin} {w : Nat → BitVec 64}
    (hcin : (cinBit0.eval w).toNat < 2)
    (hsat : (add64ModRow aW bW cinBit0 sumW).Sat w) :
    (w sumW).toNat = ((w aW).toNat + (w bW).toNat + (cinBit0.eval w).toNat) % 2 ^ 64 := by
  let av := w aW
  let bv := w bW
  let sv := w sumW
  let cv := cinBit0.eval w
  let kv := av ^^^ bv ^^^ sv
  have hsll_xor : ∀ x y : BitVec 64, (x ^^^ y) <<< 1 = (x <<< 1) ^^^ (y <<< 1) := by
    intro x y; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
    by_cases h : i < 1 <;> simp [h]
  have hrow : (((bv ^^^ sv) <<< 1) &&& ((av ^^^ sv) <<< 1)) = ((kv <<< 1) ^^^ kv) ^^^ cv := by
    rw [WordAndRow.sat_iff] at hsat
    simp only [add64ModRow, WordLin.eval_xorC, WordLin.eval_shift, WordLin.eval_word,
      eval_sll_lt 1 1 rfl (by decide)] at hsat
    simpa only [hsll_xor, av, bv, sv, cv, kv] using hsat
  obtain ⟨hcv0, hcvHi⟩ := bitvec_toNat_lt2_iff cv hcin
  have hcarry : ∀ i, i < 64 → kv.getLsbD i = BitVec.carry i av bv (cv.getLsbD 0) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 := congrArg (fun v => v.getLsbD 0) hrow
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
        show (0 : Nat) < 64 by decide, decide_true, Bool.true_and,
        show (0 : Nat) < 1 by decide, Bool.not_true, Bool.false_and, Bool.false_xor] at h0
      rw [BitVec.carry_zero]
      revert h0
      cases kv.getLsbD 0 <;> cases cv.getLsbD 0 <;> decide
    | succ j ih =>
      intro hj
      have h1 := congrArg (fun v => v.getLsbD (j + 1)) hrow
      have hng : ¬ (j + 1 < 1) := by omega
      have hcvj : cv.getLsbD (j + 1) = false := hcvHi (j + 1) (by omega)
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
        hj, decide_true, Bool.true_and, hng, decide_false, Bool.not_false,
        Nat.add_sub_cancel, hcvj, Bool.xor_false] at h1
      rw [BitVec.carry_succ, ← ih (by omega)]
      have hkvj : kv.getLsbD j = (av.getLsbD j ^^ bv.getLsbD j ^^ sv.getLsbD j) := by
        simp [kv, BitVec.getLsbD_xor]
      rw [hkvj] at h1 ⊢
      revert h1
      cases av.getLsbD j <;> cases bv.getLsbD j <;> cases sv.getLsbD j <;>
        cases kv.getLsbD (j + 1) <;> decide
  have hbv : sv = av + bv + BitVec.setWidth 64 (BitVec.ofBool (cv.getLsbD 0)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_add_add_bool hi, ← hcarry i hi]
    simp only [kv, BitVec.getLsbD_xor]
    cases av.getLsbD i <;> cases bv.getLsbD i <;> cases sv.getLsbD i <;> rfl
  change sv.toNat = (av.toNat + bv.toNat + cv.toNat) % 2 ^ 64
  rw [hbv, BitVec.toNat_add, BitVec.toNat_add, Nat.mod_add_mod]
  have hcb : (BitVec.setWidth 64 (BitVec.ofBool (cv.getLsbD 0))).toNat = cv.toNat := by
    rw [hcv0]
    cases cv.getLsbD 0 <;> decide
  rw [hcb]

/-! ## 5. RFC 8439 ChaCha20 20-Round Word Circuit & Soundness Proofs -/

/-- RFC 8439 §2.3 ChaCha20 constants packed into two little-endian 64-bit words. -/
def chachaConst0 : BitVec 64 := 0x3320646e61707865#64
def chachaConst1 : BitVec 64 := 0x6b20657479622d32#64

/-- Packed 4-element 64-bit ChaCha20 state (representing 16 × 32-bit words as 8 lane pairs). -/
abbrev ChaChaStateBV := Fin 8 → BitVec 64
abbrev ChaChaStateLin := Fin 8 → WordLin

/-- Reference RFC 8439 quarter-round pair on 4 packed 64-bit words `(a, b, c, d)`. -/
def qrPairBV (a b c d : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let a1 := add32Pair a b
  let d1 := rotr32BV 16 (d ^^^ a1)
  let c1 := add32Pair c d1
  let b1 := rotr32BV 20 (b ^^^ c1)
  let a2 := add32Pair a1 b1
  let d2 := rotr32BV 24 (d1 ^^^ a2)
  let c2 := add32Pair c1 d2
  let b2 := rotr32BV 25 (b1 ^^^ c2)
  (a2, b2, c2, d2)

/-- Rotate a 4 × 32-bit ChaCha20 matrix row left by 1 word (`(w0, w1, w2, w3) ↦ (w1, w2, w3, w0)`). -/
def rotRowLeft1BV (x0 x1 : BitVec 64) : BitVec 64 × BitVec 64 :=
  (laneMoveBV true false x0 ^^^ laneMoveBV false true x1,
   laneMoveBV true false x1 ^^^ laneMoveBV false true x0)

/-- Rotate a 4 × 32-bit ChaCha20 matrix row right by 1 word (`(w0, w1, w2, w3) ↦ (w3, w0, w1, w2)`). -/
def rotRowRight1BV (x0 x1 : BitVec 64) : BitVec 64 × BitVec 64 :=
  (laneMoveBV true false x1 ^^^ laneMoveBV false true x0,
   laneMoveBV true false x0 ^^^ laneMoveBV false true x1)

/-- One RFC 8439 ChaCha20 double-round (4 column quarter-rounds + 4 diagonal quarter-rounds). -/
def chacha20DoubleRoundBV (st : ChaChaStateBV) : ChaChaStateBV :=
  let (r00, r10, r20, r30) := qrPairBV (st 0) (st 2) (st 4) (st 6)
  let (r01, r11, r21, r31) := qrPairBV (st 1) (st 3) (st 5) (st 7)
  let (d10, d11) := rotRowLeft1BV r10 r11
  let (d20, d21) := (r21, r20)
  let (d30, d31) := rotRowRight1BV r30 r31
  let (r00', d10', d20', d30') := qrPairBV r00 d10 d20 d30
  let (r01', d11', d21', d31') := qrPairBV r01 d11 d21 d31
  let (u10, u11) := rotRowRight1BV d10' d11'
  let (u20, u21) := (d21', d20')
  let (u30, u31) := rotRowLeft1BV d30' d31'
  fun
    | ⟨0, _⟩ => r00'
    | ⟨1, _⟩ => r01'
    | ⟨2, _⟩ => u10
    | ⟨3, _⟩ => u11
    | ⟨4, _⟩ => u20
    | ⟨5, _⟩ => u21
    | ⟨6, _⟩ => u30
    | ⟨7, _⟩ => u31

/-- 20-round (10 double-round) RFC 8439 ChaCha20 core permutation. -/
def chacha20RoundsBV (n : Nat) (st : ChaChaStateBV) : ChaChaStateBV :=
  match n with
  | 0 => st
  | k + 1 => chacha20RoundsBV k (chacha20DoubleRoundBV st)

/-- Symbolic quarter-round pair emitter allocating 4 intermediate sum words `[nextW .. nextW + 3]`. -/
def emitQrPair (a b c d : WordLin) (nextW : Nat) :
    (WordLin × WordLin × WordLin × WordLin) × List WordAndRow × Nat :=
  let a1W := nextW
  let r0 := add32SingleEntryLin a b (WordLin.word a1W)
  let a1 := WordLin.word a1W
  let d1 := (d.xorC a1).applyRotr32 16

  let c1W := nextW + 1
  let r1 := add32SingleEntryLin c d1 (WordLin.word c1W)
  let c1 := WordLin.word c1W
  let b1 := (b.xorC c1).applyRotr32 20

  let a2W := nextW + 2
  let r2 := add32SingleEntryLin a1 b1 (WordLin.word a2W)
  let a2 := WordLin.word a2W
  let d2 := (d1.xorC a2).applyRotr32 24

  let c2W := nextW + 3
  let r3 := add32SingleEntryLin c1 d2 (WordLin.word c2W)
  let c2 := WordLin.word c2W
  let b2 := (b1.xorC c2).applyRotr32 25

  ((a2, b2, c2, d2), [r0, r1, r2, r3], nextW + 4)

def rotRowLeft1Lin (x0 x1 : WordLin) : WordLin × WordLin :=
  ((x0.laneMove true false).xorC (x1.laneMove false true),
   (x1.laneMove true false).xorC (x0.laneMove false true))

def rotRowRight1Lin (x0 x1 : WordLin) : WordLin × WordLin :=
  ((x1.laneMove true false).xorC (x0.laneMove false true),
   (x0.laneMove true false).xorC (x1.laneMove false true))

/-- Symbolic double-round emitter allocating 16 intermediate words and emitting 16 rows. -/
def emitDoubleRound (st : ChaChaStateLin) (nextW : Nat) :
    ChaChaStateLin × List WordAndRow × Nat :=
  let q0 := emitQrPair (st 0) (st 2) (st 4) (st 6) nextW
  let q1 := emitQrPair (st 1) (st 3) (st 5) (st 7) q0.2.2
  let d1 := rotRowLeft1Lin q0.1.2.1 q1.1.2.1
  let d3 := rotRowRight1Lin q0.1.2.2.2 q1.1.2.2.2
  let q2 := emitQrPair q0.1.1 d1.1 q1.1.2.2.1 d3.1 q1.2.2
  let q3 := emitQrPair q1.1.1 d1.2 q0.1.2.2.1 d3.2 q2.2.2
  let u1 := rotRowRight1Lin q2.1.2.1 q3.1.2.1
  let u3 := rotRowLeft1Lin q2.1.2.2.2 q3.1.2.2.2
  let nextSt : ChaChaStateLin := fun
    | ⟨0, _⟩ => q2.1.1
    | ⟨1, _⟩ => q3.1.1
    | ⟨2, _⟩ => u1.1
    | ⟨3, _⟩ => u1.2
    | ⟨4, _⟩ => q3.1.2.2.1
    | ⟨5, _⟩ => q2.1.2.2.1
    | ⟨6, _⟩ => u3.1
    | ⟨7, _⟩ => u3.2
  (nextSt, q0.2.1 ++ q1.2.1 ++ q2.2.1 ++ q3.2.1, q3.2.2)

/-- Symbolic `n`-double-round ChaCha20 emitter (`n = 10` gives 160 words and 160 rows). -/
def emitChaCha20Rounds (n : Nat) (st : ChaChaStateLin) (nextW : Nat) :
    ChaChaStateLin × List WordAndRow × Nat :=
  match n with
  | 0 => (st, [], nextW)
  | k + 1 =>
    let r1 := emitDoubleRound st nextW
    let r2 := emitChaCha20Rounds k r1.1 r1.2.2
    (r2.1, r1.2.1 ++ r2.2.1, r2.2.2)

private theorem emitQrPair_meta (a b c d : WordLin) (nextW : Nat) :
    (emitQrPair a b c d nextW).2.2 = nextW + 4 ∧
    (emitQrPair a b c d nextW).2.1.length = 4 := ⟨rfl, rfl⟩

private theorem emitQrPair_bounded {a b c d : WordLin} {nextW : Nat}
    (ha : a.Bounded nextW) (hb : b.Bounded nextW) (hc : c.Bounded nextW) (hd : d.Bounded nextW) :
    let res := emitQrPair a b c d nextW
    (res.1.1.Bounded (nextW + 4) ∧ res.1.2.1.Bounded (nextW + 4) ∧
     res.1.2.2.1.Bounded (nextW + 4) ∧ res.1.2.2.2.Bounded (nextW + 4)) ∧
    (∀ r ∈ res.2.1, r.Bounded (nextW + 4)) := by
  have ha' := WordLin.bounded_mono (by omega : nextW ≤ nextW + 4) ha
  have hb' := WordLin.bounded_mono (by omega : nextW ≤ nextW + 4) hb
  have hc' := WordLin.bounded_mono (by omega : nextW ≤ nextW + 4) hc
  have hd' := WordLin.bounded_mono (by omega : nextW ≤ nextW + 4) hd
  have ha1 : (WordLin.word nextW).Bounded (nextW + 4) := WordLin.bounded_word (by omega)
  have hd1 : ((d.xorC (WordLin.word nextW)).applyRotr32 16).Bounded (nextW + 4) :=
    WordLin.bounded_applyRotr32 (WordLin.bounded_xorC hd' ha1) 16
  have hc1 : (WordLin.word (nextW + 1)).Bounded (nextW + 4) := WordLin.bounded_word (by omega)
  have hb1 : ((b.xorC (WordLin.word (nextW + 1))).applyRotr32 20).Bounded (nextW + 4) :=
    WordLin.bounded_applyRotr32 (WordLin.bounded_xorC hb' hc1) 20
  have ha2 : (WordLin.word (nextW + 2)).Bounded (nextW + 4) := WordLin.bounded_word (by omega)
  have hd2 : ((((d.xorC (WordLin.word nextW)).applyRotr32 16).xorC (WordLin.word (nextW + 2))).applyRotr32 24).Bounded (nextW + 4) :=
    WordLin.bounded_applyRotr32 (WordLin.bounded_xorC hd1 ha2) 24
  have hc2 : (WordLin.word (nextW + 3)).Bounded (nextW + 4) := WordLin.bounded_word (by omega)
  have hb2 : ((((b.xorC (WordLin.word (nextW + 1))).applyRotr32 20).xorC (WordLin.word (nextW + 3))).applyRotr32 25).Bounded (nextW + 4) :=
    WordLin.bounded_applyRotr32 (WordLin.bounded_xorC hb1 hc2) 25
  refine ⟨⟨ha2, hb2, hc2, hd2⟩, ?_⟩
  intro r hr
  simp only [emitQrPair, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact add32SingleEntryLin_bounded ha' hb' ha1
  · exact add32SingleEntryLin_bounded hc' hd1 hc1
  · exact add32SingleEntryLin_bounded ha1 hb1 ha2
  · exact add32SingleEntryLin_bounded hc1 hd2 hc2

private theorem emitDoubleRound_meta (st : ChaChaStateLin) (nextW : Nat) :
    (emitDoubleRound st nextW).2.2 = nextW + 16 ∧
    (emitDoubleRound st nextW).2.1.length = 16 := by
  have h1 : ∀ a b c d n, (emitQrPair a b c d n).2.2 = n + 4 := fun _ _ _ _ _ => rfl
  have h2 : ∀ a b c d n, (emitQrPair a b c d n).2.1.length = 4 := fun _ _ _ _ _ => rfl
  let q0 := emitQrPair (st 0) (st 2) (st 4) (st 6) nextW
  let q1 := emitQrPair (st 1) (st 3) (st 5) (st 7) q0.2.2
  let d1 := rotRowLeft1Lin q0.1.2.1 q1.1.2.1
  let d3 := rotRowRight1Lin q0.1.2.2.2 q1.1.2.2.2
  let q2 := emitQrPair q0.1.1 d1.1 q1.1.2.2.1 d3.1 q1.2.2
  let q3 := emitQrPair q1.1.1 d1.2 q0.1.2.2.1 d3.2 q2.2.2
  constructor
  · change q3.2.2 = nextW + 16
    simp only [q3, q2, q1, q0, h1]
  · change (q0.2.1 ++ q1.2.1 ++ q2.2.1 ++ q3.2.1).length = 16
    simp only [List.length_append, q0, q1, q2, q3, h2]

private theorem emitDoubleRound_bounded (st : ChaChaStateLin) (nextW : Nat)
    (hst : ∀ i, (st i).Bounded nextW) :
    (∀ i, ((emitDoubleRound st nextW).1 i).Bounded (nextW + 16)) ∧
    (∀ r ∈ (emitDoubleRound st nextW).2.1, r.Bounded (nextW + 16)) := by
  unfold emitDoubleRound
  obtain ⟨⟨hr00, hr10, hr20, hr30⟩, hrows0⟩ := emitQrPair_bounded (hst 0) (hst 2) (hst 4) (hst 6)
  have hw1 : (emitQrPair (st 0) (st 2) (st 4) (st 6) nextW).2.2 = nextW + 4 := rfl
  generalize hq0 : emitQrPair (st 0) (st 2) (st 4) (st 6) nextW = q0 at hr00 hr10 hr20 hr30 hrows0 hw1 ⊢
  rcases q0 with ⟨⟨r00, r10, r20, r30⟩, rows0, w1⟩
  dsimp only at hr00 hr10 hr20 hr30 hrows0 hw1 ⊢
  subst hw1
  have hst4 : ∀ i, (st i).Bounded (nextW + 4) := fun i => WordLin.bounded_mono (by omega) (hst i)
  obtain ⟨⟨hr01, hr11, hr21, hr31⟩, hrows1⟩ := emitQrPair_bounded (hst4 1) (hst4 3) (hst4 5) (hst4 7)
  have hw2 : (emitQrPair (st 1) (st 3) (st 5) (st 7) (nextW + 4)).2.2 = nextW + 8 := rfl
  generalize hq1 : emitQrPair (st 1) (st 3) (st 5) (st 7) (nextW + 4) = q1 at hr01 hr11 hr21 hr31 hrows1 hw2 ⊢
  rcases q1 with ⟨⟨r01, r11, r21, r31⟩, rows1, w2⟩
  dsimp only at hr01 hr11 hr21 hr31 hrows1 hw2 ⊢
  subst hw2
  have hr00_8 := WordLin.bounded_mono (by omega : nextW + 4 ≤ nextW + 8) hr00
  have hr10_8 := WordLin.bounded_mono (by omega : nextW + 4 ≤ nextW + 8) hr10
  have hr20_8 := WordLin.bounded_mono (by omega : nextW + 4 ≤ nextW + 8) hr20
  have hr30_8 := WordLin.bounded_mono (by omega : nextW + 4 ≤ nextW + 8) hr30
  have hd10 : (rotRowLeft1Lin r10 r11).1.Bounded (nextW + 8) :=
    WordLin.bounded_xorC (WordLin.bounded_laneMove hr10_8 true false) (WordLin.bounded_laneMove hr11 false true)
  have hd11 : (rotRowLeft1Lin r10 r11).2.Bounded (nextW + 8) :=
    WordLin.bounded_xorC (WordLin.bounded_laneMove hr11 true false) (WordLin.bounded_laneMove hr10_8 false true)
  have hd30 : (rotRowRight1Lin r30 r31).1.Bounded (nextW + 8) :=
    WordLin.bounded_xorC (WordLin.bounded_laneMove hr31 true false) (WordLin.bounded_laneMove hr30_8 false true)
  have hd31 : (rotRowRight1Lin r30 r31).2.Bounded (nextW + 8) :=
    WordLin.bounded_xorC (WordLin.bounded_laneMove hr30_8 true false) (WordLin.bounded_laneMove hr31 false true)
  generalize hd1_eq : rotRowLeft1Lin r10 r11 = d1 at hd10 hd11 ⊢
  rcases d1 with ⟨d10, d11⟩
  generalize hd3_eq : rotRowRight1Lin r30 r31 = d3 at hd30 hd31 ⊢
  rcases d3 with ⟨d30, d31⟩
  dsimp only at hd10 hd11 hd30 hd31 ⊢
  obtain ⟨⟨hr00', hd10', hd20', hd30'⟩, hrows2⟩ := emitQrPair_bounded hr00_8 hd10 hr21 hd30
  have hw3 : (emitQrPair r00 d10 r21 d30 (nextW + 8)).2.2 = nextW + 12 := rfl
  generalize hq2 : emitQrPair r00 d10 r21 d30 (nextW + 8) = q2 at hr00' hd10' hd20' hd30' hrows2 hw3 ⊢
  rcases q2 with ⟨⟨r00', d10', d20', d30'⟩, rows2, w3⟩
  dsimp only at hr00' hd10' hd20' hd30' hrows2 hw3 ⊢
  subst hw3
  have hr01_12 := WordLin.bounded_mono (by omega : nextW + 8 ≤ nextW + 12) hr01
  have hd11_12 := WordLin.bounded_mono (by omega : nextW + 8 ≤ nextW + 12) hd11
  have hr20_12 := WordLin.bounded_mono (by omega : nextW + 8 ≤ nextW + 12) hr20_8
  have hd31_12 := WordLin.bounded_mono (by omega : nextW + 8 ≤ nextW + 12) hd31
  obtain ⟨⟨hr01', hd11', hd21', hd31'⟩, hrows3⟩ := emitQrPair_bounded hr01_12 hd11_12 hr20_12 hd31_12
  generalize hq3 : emitQrPair r01 d11 r20 d31 (nextW + 12) = q3 at hr01' hd11' hd21' hd31' hrows3 ⊢
  rcases q3 with ⟨⟨r01', d11', d21', d31'⟩, rows3, w4⟩
  dsimp only at hr01' hd11' hd21' hd31' hrows3 ⊢
  have hr00'_16 := WordLin.bounded_mono (by omega : nextW + 12 ≤ nextW + 16) hr00'
  have hd10'_16 := WordLin.bounded_mono (by omega : nextW + 12 ≤ nextW + 16) hd10'
  have hd20'_16 := WordLin.bounded_mono (by omega : nextW + 12 ≤ nextW + 16) hd20'
  have hd30'_16 := WordLin.bounded_mono (by omega : nextW + 12 ≤ nextW + 16) hd30'
  constructor
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact hr00'_16
    | 1, _ => exact hr01'
    | 2, _ => exact WordLin.bounded_xorC (WordLin.bounded_laneMove hd11' true false) (WordLin.bounded_laneMove hd10'_16 false true)
    | 3, _ => exact WordLin.bounded_xorC (WordLin.bounded_laneMove hd10'_16 true false) (WordLin.bounded_laneMove hd11' false true)
    | 4, _ => exact hd21'
    | 5, _ => exact hd20'_16
    | 6, _ => exact WordLin.bounded_xorC (WordLin.bounded_laneMove hd30'_16 true false) (WordLin.bounded_laneMove hd31' false true)
    | 7, _ => exact WordLin.bounded_xorC (WordLin.bounded_laneMove hd31' true false) (WordLin.bounded_laneMove hd30'_16 false true)
  · intro r hr
    simp only [List.mem_append] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · exact WordAndRow.bounded_mono (by omega) (hrows0 r hr)
    · exact WordAndRow.bounded_mono (by omega) (hrows1 r hr)
    · exact WordAndRow.bounded_mono (by omega) (hrows2 r hr)
    · exact hrows3 r hr

private theorem emitChaCha20Rounds_meta :
    ∀ (n : Nat) (st : ChaChaStateLin) (nextW : Nat),
      (emitChaCha20Rounds n st nextW).2.2 = nextW + 16 * n ∧
      (emitChaCha20Rounds n st nextW).2.1.length = 16 * n
  | 0, _, _ => ⟨by simp [emitChaCha20Rounds], by simp [emitChaCha20Rounds]⟩
  | k + 1, st, nextW => by
    unfold emitChaCha20Rounds
    dsimp only
    obtain ⟨hw1, hl1⟩ := emitDoubleRound_meta st nextW
    obtain ⟨hw2, hl2⟩ := emitChaCha20Rounds_meta k (emitDoubleRound st nextW).1 (emitDoubleRound st nextW).2.2
    rw [List.length_append, hw2, hl2, hw1, hl1]
    omega

private theorem emitChaCha20Rounds_bounded :
    ∀ (n : Nat) (st : ChaChaStateLin) (nextW : Nat),
      (∀ i, (st i).Bounded nextW) →
      (∀ i, ((emitChaCha20Rounds n st nextW).1 i).Bounded (nextW + 16 * n)) ∧
      (∀ r ∈ (emitChaCha20Rounds n st nextW).2.1, r.Bounded (nextW + 16 * n))
  | 0, st, nextW, hst => ⟨by simpa [emitChaCha20Rounds] using hst, fun _ h => nomatch h⟩
  | k + 1, st, nextW, hst => by
    unfold emitChaCha20Rounds
    dsimp only
    obtain ⟨hw1, _⟩ := emitDoubleRound_meta st nextW
    obtain ⟨hst1, hrows1⟩ := emitDoubleRound_bounded st nextW hst
    have hst1' : ∀ i, ((emitDoubleRound st nextW).1 i).Bounded (emitDoubleRound st nextW).2.2 := by
      rw [hw1]; exact hst1
    obtain ⟨hst2, hrows2⟩ := emitChaCha20Rounds_bounded k _ _ hst1'
    have heq : (emitDoubleRound st nextW).2.2 + 16 * k = nextW + 16 * (k + 1) := by omega
    rw [heq] at hst2 hrows2
    refine ⟨hst2, fun r hr => ?_⟩
    rcases List.mem_append.mp hr with hr1 | hr2
    · exact WordAndRow.bounded_mono (by omega) (hrows1 r hr1)
    · exact hrows2 r hr2

private theorem emitQrPair_sound {a b c d : WordLin} (ha : a.Lane32Only) (hb : b.Lane32Only)
    (hc : c.Lane32Only) (hd : d.Lane32Only) (nextW : Nat) (w : Nat → BitVec 64)
    (hsat : ∀ r ∈ (emitQrPair a b c d nextW).2.1, r.Sat w) :
    let res := (emitQrPair a b c d nextW).1
    (res.1.Lane32Only ∧ res.2.1.Lane32Only ∧ res.2.2.1.Lane32Only ∧ res.2.2.2.Lane32Only) ∧
    (res.1.eval w, res.2.1.eval w, res.2.2.1.eval w, res.2.2.2.eval w) =
      qrPairBV (a.eval w) (b.eval w) (c.eval w) (d.eval w) := by
  have ha1L : (WordLin.word nextW).Lane32Only := WordLin.lane32Only_word _
  have hd1L : ((d.xorC (WordLin.word nextW)).applyRotr32 16).Lane32Only :=
    WordLin.lane32Only_applyRotr32 (WordLin.lane32Only_xorC hd ha1L) 16
  have hc1L : (WordLin.word (nextW + 1)).Lane32Only := WordLin.lane32Only_word _
  have hb1L : ((b.xorC (WordLin.word (nextW + 1))).applyRotr32 20).Lane32Only :=
    WordLin.lane32Only_applyRotr32 (WordLin.lane32Only_xorC hb hc1L) 20
  have ha2L : (WordLin.word (nextW + 2)).Lane32Only := WordLin.lane32Only_word _
  have hd2L : ((((d.xorC (WordLin.word nextW)).applyRotr32 16).xorC (WordLin.word (nextW + 2))).applyRotr32 24).Lane32Only :=
    WordLin.lane32Only_applyRotr32 (WordLin.lane32Only_xorC hd1L ha2L) 24
  have hc2L : (WordLin.word (nextW + 3)).Lane32Only := WordLin.lane32Only_word _
  have hb2L : ((((b.xorC (WordLin.word (nextW + 1))).applyRotr32 20).xorC (WordLin.word (nextW + 3))).applyRotr32 25).Lane32Only :=
    WordLin.lane32Only_applyRotr32 (WordLin.lane32Only_xorC hb1L hc2L) 25
  have hr0 := add32SingleEntryLin_sound ha hb ha1L w (hsat _ (by simp [emitQrPair]))
  have hr1 := add32SingleEntryLin_sound hc hd1L hc1L w (hsat _ (by simp [emitQrPair]))
  have hr2 := add32SingleEntryLin_sound ha1L hb1L ha2L w (hsat _ (by simp [emitQrPair]))
  have hr3 := add32SingleEntryLin_sound hc1L hd2L hc2L w (hsat _ (by simp [emitQrPair]))
  have hd1E : ((d.xorC (WordLin.word nextW)).applyRotr32 16).eval w =
      rotr32BV 16 (d.eval w ^^^ add32Pair (a.eval w) (b.eval w)) := by
    rw [WordLin.eval_applyRotr32 (WordLin.lane32Only_xorC hd ha1L), WordLin.eval_xorC, hr0]; rfl
  rw [hd1E] at hr1
  have hb1E : ((b.xorC (WordLin.word (nextW + 1))).applyRotr32 20).eval w =
      rotr32BV 20 (b.eval w ^^^ add32Pair (c.eval w) (rotr32BV 16 (d.eval w ^^^ add32Pair (a.eval w) (b.eval w)))) := by
    rw [WordLin.eval_applyRotr32 (WordLin.lane32Only_xorC hb hc1L), WordLin.eval_xorC, hr1]; rfl
  rw [hr0, hb1E] at hr2
  have hd2E : ((((d.xorC (WordLin.word nextW)).applyRotr32 16).xorC (WordLin.word (nextW + 2))).applyRotr32 24).eval w =
      rotr32BV 24 (rotr32BV 16 (d.eval w ^^^ add32Pair (a.eval w) (b.eval w)) ^^^
        add32Pair (add32Pair (a.eval w) (b.eval w))
          (rotr32BV 20 (b.eval w ^^^ add32Pair (c.eval w) (rotr32BV 16 (d.eval w ^^^ add32Pair (a.eval w) (b.eval w)))))) := by
    rw [WordLin.eval_applyRotr32 (WordLin.lane32Only_xorC hd1L ha2L), WordLin.eval_xorC, hd1E, hr2]; rfl
  rw [hr1, hd2E] at hr3
  have hb2E : ((((b.xorC (WordLin.word (nextW + 1))).applyRotr32 20).xorC (WordLin.word (nextW + 3))).applyRotr32 25).eval w =
      rotr32BV 25 (rotr32BV 20 (b.eval w ^^^ add32Pair (c.eval w) (rotr32BV 16 (d.eval w ^^^ add32Pair (a.eval w) (b.eval w)))) ^^^
        add32Pair (add32Pair (c.eval w) (rotr32BV 16 (d.eval w ^^^ add32Pair (a.eval w) (b.eval w))))
          (rotr32BV 24 (rotr32BV 16 (d.eval w ^^^ add32Pair (a.eval w) (b.eval w)) ^^^
            add32Pair (add32Pair (a.eval w) (b.eval w))
              (rotr32BV 20 (b.eval w ^^^ add32Pair (c.eval w) (rotr32BV 16 (d.eval w ^^^ add32Pair (a.eval w) (b.eval w)))))))) := by
    rw [WordLin.eval_applyRotr32 (WordLin.lane32Only_xorC hb1L hc2L), WordLin.eval_xorC, hb1E, hr3]; rfl
  refine ⟨⟨ha2L, hb2L, hc2L, hd2L⟩, ?_⟩
  simp only [emitQrPair, qrPairBV, hr2, hb2E, hr3, hd2E]

private theorem rotRowLeft1Lin_sound {x0 x1 : WordLin} (h0 : x0.Lane32Only) (h1 : x1.Lane32Only)
    (w : Nat → BitVec 64) :
    let res := rotRowLeft1Lin x0 x1
    (res.1.Lane32Only ∧ res.2.Lane32Only) ∧
    (res.1.eval w, res.2.eval w) = rotRowLeft1BV (x0.eval w) (x1.eval w) := by
  refine ⟨⟨WordLin.lane32Only_xorC (WordLin.lane32Only_laneMove h0 true false) (WordLin.lane32Only_laneMove h1 false true),
           WordLin.lane32Only_xorC (WordLin.lane32Only_laneMove h1 true false) (WordLin.lane32Only_laneMove h0 false true)⟩, ?_⟩
  simp only [rotRowLeft1Lin, rotRowLeft1BV, WordLin.eval_xorC,
    WordLin.eval_laneMove h0, WordLin.eval_laneMove h1]

private theorem rotRowRight1Lin_sound {x0 x1 : WordLin} (h0 : x0.Lane32Only) (h1 : x1.Lane32Only)
    (w : Nat → BitVec 64) :
    let res := rotRowRight1Lin x0 x1
    (res.1.Lane32Only ∧ res.2.Lane32Only) ∧
    (res.1.eval w, res.2.eval w) = rotRowRight1BV (x0.eval w) (x1.eval w) := by
  refine ⟨⟨WordLin.lane32Only_xorC (WordLin.lane32Only_laneMove h1 true false) (WordLin.lane32Only_laneMove h0 false true),
           WordLin.lane32Only_xorC (WordLin.lane32Only_laneMove h0 true false) (WordLin.lane32Only_laneMove h1 false true)⟩, ?_⟩
  simp only [rotRowRight1Lin, rotRowRight1BV, WordLin.eval_xorC,
    WordLin.eval_laneMove h0, WordLin.eval_laneMove h1]

private theorem emitDoubleRound_sound (st : ChaChaStateLin) (hst : ∀ i, (st i).Lane32Only)
    (nextW : Nat) (w : Nat → BitVec 64)
    (hsat : ∀ r ∈ (emitDoubleRound st nextW).2.1, r.Sat w) :
    (∀ i, ((emitDoubleRound st nextW).1 i).Lane32Only) ∧
    (fun i => ((emitDoubleRound st nextW).1 i).eval w) =
      chacha20DoubleRoundBV (fun i => (st i).eval w) := by
  have hmem : ∀ {a b c d : List WordAndRow},
      (∀ r ∈ a ++ b ++ c ++ d, r.Sat w) →
      (∀ r ∈ a, r.Sat w) ∧ (∀ r ∈ b, r.Sat w) ∧ (∀ r ∈ c, r.Sat w) ∧ (∀ r ∈ d, r.Sat w) := by
    intro a b c d h
    refine ⟨fun r hr => h r (by simp [hr]), fun r hr => h r (by simp [hr]),
            fun r hr => h r (by simp [hr]), fun r hr => h r (by simp [hr])⟩
  unfold emitDoubleRound at hsat ⊢
  generalize hq0_eq : emitQrPair (st 0) (st 2) (st 4) (st 6) nextW = q0 at hsat ⊢
  rcases q0 with ⟨⟨r00, r10, r20, r30⟩, rows0, w1⟩
  dsimp only at hsat ⊢
  generalize hq1_eq : emitQrPair (st 1) (st 3) (st 5) (st 7) w1 = q1 at hsat ⊢
  rcases q1 with ⟨⟨r01, r11, r21, r31⟩, rows1, w2⟩
  dsimp only at hsat ⊢
  generalize hd1_eq : rotRowLeft1Lin r10 r11 = d1 at hsat ⊢
  rcases d1 with ⟨d10, d11⟩
  dsimp only at hsat ⊢
  generalize hd3_eq : rotRowRight1Lin r30 r31 = d3 at hsat ⊢
  rcases d3 with ⟨d30, d31⟩
  dsimp only at hsat ⊢
  generalize hq2_eq : emitQrPair r00 d10 r21 d30 w2 = q2 at hsat ⊢
  rcases q2 with ⟨⟨r00', d10', d20', d30'⟩, rows2, w3⟩
  dsimp only at hsat ⊢
  generalize hq3_eq : emitQrPair r01 d11 r20 d31 w3 = q3 at hsat ⊢
  rcases q3 with ⟨⟨r01', d11', d21', d31'⟩, rows3, w4⟩
  dsimp only at hsat ⊢
  obtain ⟨hs0, hs1, hs2, hs3⟩ := hmem hsat
  have hq0_s := emitQrPair_sound (hst 0) (hst 2) (hst 4) (hst 6) nextW w (by rw [hq0_eq]; exact hs0)
  rw [hq0_eq] at hq0_s
  obtain ⟨⟨hr00L, hr10L, hr20L, hr30L⟩, hq0⟩ := hq0_s
  have hq1_s := emitQrPair_sound (hst 1) (hst 3) (hst 5) (hst 7) w1 w (by rw [hq1_eq]; exact hs1)
  rw [hq1_eq] at hq1_s
  obtain ⟨⟨hr01L, hr11L, hr21L, hr31L⟩, hq1⟩ := hq1_s
  have hd1_s := rotRowLeft1Lin_sound hr10L hr11L w
  rw [hd1_eq] at hd1_s
  obtain ⟨⟨hd10L, hd11L⟩, hd1E⟩ := hd1_s
  have hd3_s := rotRowRight1Lin_sound hr30L hr31L w
  rw [hd3_eq] at hd3_s
  obtain ⟨⟨hd30L, hd31L⟩, hd3E⟩ := hd3_s
  have hq2_s := emitQrPair_sound hr00L hd10L hr21L hd30L w2 w (by rw [hq2_eq]; exact hs2)
  rw [hq2_eq] at hq2_s
  obtain ⟨⟨hr00'L, hd10'L, hd20'L, hd30'L⟩, hq2⟩ := hq2_s
  have hq3_s := emitQrPair_sound hr01L hd11L hr20L hd31L w3 w (by rw [hq3_eq]; exact hs3)
  rw [hq3_eq] at hq3_s
  obtain ⟨⟨hr01'L, hd11'L, hd21'L, hd31'L⟩, hq3⟩ := hq3_s
  obtain ⟨⟨hu10L, hu11L⟩, hu1E⟩ := rotRowRight1Lin_sound hd10'L hd11'L w
  obtain ⟨⟨hu30L, hu31L⟩, hu3E⟩ := rotRowLeft1Lin_sound hd30'L hd31'L w
  constructor
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact hr00'L
    | 1, _ => exact hr01'L
    | 2, _ => exact hu10L
    | 3, _ => exact hu11L
    | 4, _ => exact hd21'L
    | 5, _ => exact hd20'L
    | 6, _ => exact hu30L
    | 7, _ => exact hu31L
  · funext ⟨i, hi⟩
    unfold chacha20DoubleRoundBV
    rw [← hq0, ← hq1]
    dsimp only
    rw [← hd1E, ← hd3E]
    dsimp only
    rw [← hq2, ← hq3]
    dsimp only
    rw [← hu1E, ← hu3E]
    dsimp only
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl

/-- Soundness of `emitChaCha20Rounds` for any number of double-rounds `n`. -/
theorem emitChaCha20Rounds_sound :
    ∀ (n : Nat) (st : ChaChaStateLin) (_ : ∀ i, (st i).Lane32Only) (nextW : Nat) (w : Nat → BitVec 64),
      (∀ r ∈ (emitChaCha20Rounds n st nextW).2.1, r.Sat w) →
      (∀ i, ((emitChaCha20Rounds n st nextW).1 i).Lane32Only) ∧
      (fun i => ((emitChaCha20Rounds n st nextW).1 i).eval w) =
        chacha20RoundsBV n (fun i => (st i).eval w)
  | 0, st, hst, _, _, _ => ⟨hst, rfl⟩
  | k + 1, st, hst, nextW, w, hsat => by
    unfold emitChaCha20Rounds at hsat ⊢
    dsimp only at hsat ⊢
    have hsat1 : ∀ r ∈ (emitDoubleRound st nextW).2.1, r.Sat w :=
      fun r hr => hsat r (List.mem_append_left _ hr)
    have hsat2 : ∀ r ∈ (emitChaCha20Rounds k (emitDoubleRound st nextW).1 (emitDoubleRound st nextW).2.2).2.1, r.Sat w :=
      fun r hr => hsat r (List.mem_append_right _ hr)
    obtain ⟨hst1, hev1⟩ := emitDoubleRound_sound st hst nextW w hsat1
    obtain ⟨hst2, hev2⟩ := emitChaCha20Rounds_sound k _ hst1 _ w hsat2
    refine ⟨hst2, ?_⟩
    rw [hev2, hev1]
    rfl

/-- Initial ChaCha20 state `WordLin` for both OTK (`ctr_nonce0 = nonce_w[0]`) and encryption blocks.
Word indices: `0..3 = key`, `4 = ctr_nonce0`, `5 = nonce_w[1]`. -/
def chachaInitLin : ChaChaStateLin
  | ⟨0, _⟩ => WordLin.const chachaConst0
  | ⟨1, _⟩ => WordLin.const chachaConst1
  | ⟨2, _⟩ => WordLin.word 0
  | ⟨3, _⟩ => WordLin.word 1
  | ⟨4, _⟩ => WordLin.word 2
  | ⟨5, _⟩ => WordLin.word 3
  | ⟨6, _⟩ => WordLin.word 4
  | ⟨7, _⟩ => WordLin.word 5

def chachaInitBV (w : Nat → BitVec 64) : ChaChaStateBV :=
  fun i => (chachaInitLin i).eval w

private theorem chachaInitLin_lane32Only (i : Fin 8) : (chachaInitLin i).Lane32Only := by
  match i with
  | ⟨0, _⟩ => exact WordLin.lane32Only_const _
  | ⟨1, _⟩ => exact WordLin.lane32Only_const _
  | ⟨2, _⟩ => exact WordLin.lane32Only_word _
  | ⟨3, _⟩ => exact WordLin.lane32Only_word _
  | ⟨4, _⟩ => exact WordLin.lane32Only_word _
  | ⟨5, _⟩ => exact WordLin.lane32Only_word _
  | ⟨6, _⟩ => exact WordLin.lane32Only_word _
  | ⟨7, _⟩ => exact WordLin.lane32Only_word _

private theorem chachaInitLin_bounded (i : Fin 8) : (chachaInitLin i).Bounded 6 := by
  match i with
  | ⟨0, _⟩ => exact WordLin.bounded_const 6 _
  | ⟨1, _⟩ => exact WordLin.bounded_const 6 _
  | ⟨2, _⟩ => exact WordLin.bounded_word (by decide)
  | ⟨3, _⟩ => exact WordLin.bounded_word (by decide)
  | ⟨4, _⟩ => exact WordLin.bounded_word (by decide)
  | ⟨5, _⟩ => exact WordLin.bounded_word (by decide)
  | ⟨6, _⟩ => exact WordLin.bounded_word (by decide)
  | ⟨7, _⟩ => exact WordLin.bounded_word (by decide)

/-- Parameterized ChaCha20 OTK program over `n` double-rounds (`n = 10` is RFC 8439 ChaCha20). -/
def chacha20OtkProgOf (n : Nat) : WordProg :=
  let res := emitChaCha20Rounds n chachaInitLin 6
  let ffRows := [
    add32SingleEntryLin (res.1 0) (chachaInitLin 0) (WordLin.word res.2.2),
    add32SingleEntryLin (res.1 1) (chachaInitLin 1) (WordLin.word (res.2.2 + 1)),
    add32SingleEntryLin (res.1 2) (chachaInitLin 2) (WordLin.word (res.2.2 + 2)),
    add32SingleEntryLin (res.1 3) (chachaInitLin 3) (WordLin.word (res.2.2 + 3))
  ]
  ⟨res.2.2 + 4, res.2.1 ++ ffRows⟩

/-- **Gadget 1 (`chacha20_otk.wprog`)**: 170 words, 164 rows.
* `0..3`: `key[0..3]`
* `4..5`: `nonce_w[0..1]` (`counter = 0`)
* `6..165`: `160` round intermediate words
* `166..169`: `otk[0..3]` (`r_raw || s`). -/
def chacha20OtkProg : WordProg := chacha20OtkProgOf 10

private theorem chacha20OtkFrom_sound (st : ChaChaStateLin) (nextW : Nat) (w : Nat → BitVec 64)
    (hstL : ∀ i, (st i).Lane32Only)
    (hff : ∀ r ∈ [
        add32SingleEntryLin (st 0) (chachaInitLin 0) (WordLin.word nextW),
        add32SingleEntryLin (st 1) (chachaInitLin 1) (WordLin.word (nextW + 1)),
        add32SingleEntryLin (st 2) (chachaInitLin 2) (WordLin.word (nextW + 2)),
        add32SingleEntryLin (st 3) (chachaInitLin 3) (WordLin.word (nextW + 3))
      ], r.Sat w) :
    ∀ (i : Fin 4),
      w (nextW + i.val) = add32Pair ((st ⟨i.val, by omega⟩).eval w) (chachaInitBV w ⟨i.val, by omega⟩) := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ =>
    have h := add32SingleEntryLin_sound (hstL 0) (chachaInitLin_lane32Only 0) (WordLin.lane32Only_word nextW) w
      (hff _ (List.mem_cons_self))
    rw [WordLin.eval_word] at h
    exact h
  | 1, _ =>
    have h := add32SingleEntryLin_sound (hstL 1) (chachaInitLin_lane32Only 1) (WordLin.lane32Only_word (nextW + 1)) w
      (hff _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [WordLin.eval_word] at h
    exact h
  | 2, _ =>
    have h := add32SingleEntryLin_sound (hstL 2) (chachaInitLin_lane32Only 2) (WordLin.lane32Only_word (nextW + 2)) w
      (hff _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [WordLin.eval_word] at h
    exact h
  | 3, _ =>
    have h := add32SingleEntryLin_sound (hstL 3) (chachaInitLin_lane32Only 3) (WordLin.lane32Only_word (nextW + 3)) w
      (hff _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    rw [WordLin.eval_word] at h
    exact h

private theorem chacha20OtkProgOf_sound (n : Nat) (w : Nat → BitVec 64) (hsat : (chacha20OtkProgOf n).Sat w) :
    ∀ (i : Fin 4),
      w (6 + 16 * n + i.val) =
        add32Pair (chacha20RoundsBV n (chachaInitBV w) ⟨i.val, by omega⟩)
          (chachaInitBV w ⟨i.val, by omega⟩) := by
  have hnext : (emitChaCha20Rounds n chachaInitLin 6).2.2 = 6 + 16 * n :=
    (emitChaCha20Rounds_meta n chachaInitLin 6).1
  have hrounds : ∀ r ∈ (emitChaCha20Rounds n chachaInitLin 6).2.1, r.Sat w :=
    fun r hr => hsat r (List.mem_append_left _ hr)
  obtain ⟨hstL, hstE⟩ := emitChaCha20Rounds_sound n chachaInitLin chachaInitLin_lane32Only 6 w hrounds
  have hff : ∀ r ∈ [
      add32SingleEntryLin ((emitChaCha20Rounds n chachaInitLin 6).1 0) (chachaInitLin 0)
        (WordLin.word (emitChaCha20Rounds n chachaInitLin 6).2.2),
      add32SingleEntryLin ((emitChaCha20Rounds n chachaInitLin 6).1 1) (chachaInitLin 1)
        (WordLin.word ((emitChaCha20Rounds n chachaInitLin 6).2.2 + 1)),
      add32SingleEntryLin ((emitChaCha20Rounds n chachaInitLin 6).1 2) (chachaInitLin 2)
        (WordLin.word ((emitChaCha20Rounds n chachaInitLin 6).2.2 + 2)),
      add32SingleEntryLin ((emitChaCha20Rounds n chachaInitLin 6).1 3) (chachaInitLin 3)
        (WordLin.word ((emitChaCha20Rounds n chachaInitLin 6).2.2 + 3))
    ], r.Sat w :=
    fun r hr => hsat r (List.mem_append_right _ hr)
  intro i
  have hi := chacha20OtkFrom_sound (emitChaCha20Rounds n chachaInitLin 6).1
    (emitChaCha20Rounds n chachaInitLin 6).2.2 w hstL hff i
  rw [hnext] at hi
  rw [hi]
  exact congrArg (fun v => add32Pair v (chachaInitBV w ⟨i.val, by omega⟩))
    (congrFun hstE ⟨i.val, by omega⟩)

/-- Soundness of `chacha20OtkProg`: every satisfying trace produces the exact RFC 8439 ChaCha20
block-0 Poly1305 OTK words `otk[i] = add32Pair (chacha20RoundsBV 10 init i) (init i)` for `i < 4`. -/
theorem chacha20Otk_sound (w : Nat → BitVec 64) (hsat : chacha20OtkProg.Sat w) :
    ∀ (i : Fin 4),
      w (166 + i.val) =
        add32Pair (chacha20RoundsBV 10 (chachaInitBV w) ⟨i.val, by omega⟩)
          (chachaInitBV w ⟨i.val, by omega⟩) :=
  chacha20OtkProgOf_sound 10 w hsat

/-- Parameterized ChaCha20 encryption block program over `n` double-rounds (`n = 10` is RFC 8439). -/
def chacha20EncBlockProgOf (n : Nat) : WordProg :=
  let res := emitChaCha20Rounds n chachaInitLin 6
  let ksRows := (List.finRange 8).map fun (i : Fin 8) =>
    let ksLin := (WordLin.word (res.2.2 + 8 + i.val)).xorC (WordLin.word (res.2.2 + i.val))
    add32SingleEntryLin (res.1 i) (chachaInitLin i) ksLin
  ⟨res.2.2 + 16, res.2.1 ++ ksRows⟩

/-- **Gadget 2 (`chacha20_enc_block.wprog`)**: 182 words, 168 rows.
* `0..3`: `key[0..3]`
* `4`: `ctr_nonce0` (`counter | (nonce[0] << 32)`)
* `5`: `nonce_w[1]` (`nonce[1] | (nonce[2] << 32)`)
* `6..165`: `160` round intermediate words
* `166..173`: `pt[0..7]`
* `174..181`: `ct[0..7]` (`ct[i] ^^^ pt[i] = keystream[i]`). -/
def chacha20EncBlockProg : WordProg := chacha20EncBlockProgOf 10

private theorem chacha20EncBlockFrom_sound (st : ChaChaStateLin) (nextW : Nat) (w : Nat → BitVec 64)
    (hstL : ∀ i, (st i).Lane32Only)
    (hks : ∀ r ∈ ((List.finRange 8).map fun (i : Fin 8) =>
        add32SingleEntryLin (st i) (chachaInitLin i)
          ((WordLin.word (nextW + 8 + i.val)).xorC (WordLin.word (nextW + i.val)))), r.Sat w) :
    ∀ (i : Fin 8),
      w (nextW + 8 + i.val) ^^^ w (nextW + i.val) =
        add32Pair ((st i).eval w) (chachaInitBV w i) := by
  intro i
  have hksL : ((WordLin.word (nextW + 8 + i.val)).xorC (WordLin.word (nextW + i.val))).Lane32Only :=
    WordLin.lane32Only_xorC (WordLin.lane32Only_word _) (WordLin.lane32Only_word _)
  have h := add32SingleEntryLin_sound (hstL i) (chachaInitLin_lane32Only i) hksL w
    (hks _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  rw [WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_word] at h
  exact h

private theorem chacha20EncBlockProgOf_sound (n : Nat) (w : Nat → BitVec 64)
    (hsat : (chacha20EncBlockProgOf n).Sat w) :
    ∀ (i : Fin 8),
      w (6 + 16 * n + 8 + i.val) ^^^ w (6 + 16 * n + i.val) =
        add32Pair (chacha20RoundsBV n (chachaInitBV w) i) (chachaInitBV w i) := by
  have hnext : (emitChaCha20Rounds n chachaInitLin 6).2.2 = 6 + 16 * n :=
    (emitChaCha20Rounds_meta n chachaInitLin 6).1
  have hrounds : ∀ r ∈ (emitChaCha20Rounds n chachaInitLin 6).2.1, r.Sat w :=
    fun r hr => hsat r (List.mem_append_left _ hr)
  obtain ⟨hstL, hstE⟩ := emitChaCha20Rounds_sound n chachaInitLin chachaInitLin_lane32Only 6 w hrounds
  have hks : ∀ r ∈ ((List.finRange 8).map fun (i : Fin 8) =>
      add32SingleEntryLin ((emitChaCha20Rounds n chachaInitLin 6).1 i) (chachaInitLin i)
        ((WordLin.word ((emitChaCha20Rounds n chachaInitLin 6).2.2 + 8 + i.val)).xorC
          (WordLin.word ((emitChaCha20Rounds n chachaInitLin 6).2.2 + i.val)))), r.Sat w :=
    fun r hr => hsat r (List.mem_append_right _ hr)
  intro i
  have hi := chacha20EncBlockFrom_sound (emitChaCha20Rounds n chachaInitLin 6).1
    (emitChaCha20Rounds n chachaInitLin 6).2.2 w hstL hks i
  rw [hnext] at hi
  rw [hi]
  exact congrArg (fun v => add32Pair v (chachaInitBV w i)) (congrFun hstE i)

/-- Soundness of `chacha20EncBlockProg`: every satisfying trace enforces
`ct[i] ^^^ pt[i] = add32Pair (chacha20RoundsBV 10 init i) (init i)` for all 8 64-bit lanes. -/
theorem chacha20EncBlock_sound (w : Nat → BitVec 64) (hsat : chacha20EncBlockProg.Sat w) :
    ∀ (i : Fin 8),
      w (174 + i.val) ^^^ w (166 + i.val) =
        add32Pair (chacha20RoundsBV 10 (chachaInitBV w) i) (chachaInitBV w i) :=
  chacha20EncBlockProgOf_sound 10 w hsat

/-! ## 6. Poly1305 `mod (2^130 - 5)` Pre-Add, Reduction & Finalization Circuits -/

/-- The Poly1305 prime `p = 2^130 - 5`. -/
def poly1305P : Nat := 2 ^ 130 - 5

def val2 (x0 x1 : BitVec 64) : Nat :=
  x0.toNat + 2 ^ 64 * x1.toNat

def val3 (x0 x1 x2 : BitVec 64) : Nat :=
  x0.toNat + 2 ^ 64 * x1.toNat + 2 ^ 128 * x2.toNat

def val4 (x0 x1 x2 x3 : BitVec 64) : Nat :=
  x0.toNat + 2 ^ 64 * x1.toNat + 2 ^ 128 * x2.toNat + 2 ^ 192 * x3.toNat

private theorem srl_eq_zero_lt {x : BitVec 64} {s : Nat}
    (h : x >>> s = 0#64) : x.toNat < 2 ^ s := by
  have hto := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hto
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hto
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos s)).mp hto

private theorem q_decomp_helpers {q0 q1 : BitVec 64} (hq1 : q1.toNat < 2 ^ 60) :
    ((q0 >>> 62) ^^^ (q1 <<< 2)).toNat = (q0 >>> 62).toNat + 4 * q1.toNat ∧
    4 * q0.toNat = (q0 <<< 2).toNat + 2 ^ 64 * (q0 >>> 62).toNat ∧
    ((q0 >>> 62) ^^^ (q1 <<< 2)) >>> 1 = (q0 >>> 63) ^^^ (q1 <<< 1) := by
  have hq1_sll2 : (q1 <<< 2).toNat = 4 * q1.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : q1.toNat * 2 ^ 2 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]; omega
  have hq1_ge60 : ∀ i, 60 ≤ i → q1.getLsbD i = false := by
    intro i hi
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ 60 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    have hdiv : q1.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  refine ⟨?_, ?_, ?_⟩
  · have hdisj : (q0 >>> 62) &&& (q1 <<< 2) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
      by_cases hlt : i < 2
      · simp [hlt]
      · have hge : 64 ≤ 62 + i := by omega
        have hz : q0.getLsbD (62 + i) = false := by
          rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : q0.toNat / 2 ^ (62 + i) = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le q0.isLt (Nat.pow_le_pow_right (by decide) hge))
          simp [hdiv]
        simp [hz]
    rw [bitvec_xor_toNat_of_and_zero hdisj, hq1_sll2]
  · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := q0.isLt
    have hdm := Nat.div_add_mod (q0.toNat * 4) (2 ^ 64)
    have hdiv : q0.toNat / 2 ^ 62 = (q0.toNat * 4) / 2 ^ 64 := by omega
    omega
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi,
      decide_true, Bool.true_and]
    congr 1
    · have : 62 + (1 + i) = 63 + i := by omega
      rw [this]
    · by_cases hi0 : i < 1
      · have hi_eq : i = 0 := by omega
        subst hi_eq
        simp
      · by_cases hi63 : 1 + i < 64
        · have hng : ¬ (1 + i < 2) := by omega
          have hsub : 1 + i - 2 = i - 1 := by omega
          simp [hi0, hi63, hng, hsub]
        · have hi_eq : i = 63 := by omega
          subst hi_eq
          have h62 : q1.getLsbD 62 = false := hq1_ge60 62 (by decide)
          simp only [show ¬ (1 + 63 < 64) by decide, decide_false, Bool.false_and,
            show ¬ (63 < 1) by decide, Bool.not_false, Bool.true_and,
            show 63 - 1 = 62 by decide, h62]

private theorem an2_xor_q0_sll2_toNat {an2 q0 : BitVec 64} (han2 : an2.toNat < 4) :
    (an2 ^^^ (q0 <<< 2)).toNat = an2.toNat + (q0 <<< 2).toNat := by
  have hdisj : an2 &&& (q0 <<< 2) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_zero]
    by_cases hlt : i < 2
    · simp [hlt]
    · have hz : an2.getLsbD i = false := by
        rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 4 ≤ 2 ^ i := by
          have : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        have hdiv : an2.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      simp [hz]
  exact bitvec_xor_toNat_of_and_zero hdisj

private theorem combine_reduce_limbs (B p0 p1 p2 p3 q0 q1 q0s2 q0hi fq0 fq1 an0 an1 an2 pc0 pc1 pc2 : Nat)
    (h5q : 5 * (q0 + B * q1) = fq0 + B * fq1)
    (hq0_4 : 4 * q0 = q0s2 + B * q0hi)
    (hp0 : p0 + fq0 = an0 + B * pc0)
    (hp1 : p1 + fq1 + pc0 = an1 + B * pc1)
    (hp2 : p2 + pc1 = an2 + q0s2 + B * pc2)
    (hp3 : p3 + pc2 = q0hi + 4 * q1) :
    (p0 + B * p1 + B * B * p2 + B * B * B * p3) + 5 * (q0 + B * q1) =
      (an0 + B * an1 + B * B * an2) + (4 * (B * B)) * (q0 + B * q1) := by
  have h1 : B * p1 + B * fq1 + B * pc0 = B * an1 + B * B * pc1 := by
    have := congrArg (B * ·) hp1
    simp only [Nat.mul_add, ← Nat.mul_assoc] at this
    exact this
  have h2 : B * B * p2 + B * B * pc1 = B * B * an2 + B * B * q0s2 + B * B * B * pc2 := by
    have := congrArg (B * B * ·) hp2
    simp only [Nat.mul_add, ← Nat.mul_assoc] at this
    exact this
  have h3 : B * B * B * p3 + B * B * B * pc2 = B * B * B * q0hi + B * B * B * (4 * q1) := by
    have := congrArg (B * B * B * ·) hp3
    simp only [Nat.mul_add] at this
    exact this
  have hq : B * B * (4 * q0) = B * B * q0s2 + B * B * B * q0hi := by
    have := congrArg (B * B * ·) hq0_4
    simp only [Nat.mul_add] at this
    rw [← Nat.mul_assoc (B * B) B q0hi] at this
    exact this
  have hmul4 : (4 * (B * B)) * (q0 + B * q1) = B * B * (4 * q0) + B * B * B * (4 * q1) := by
    rw [Nat.mul_add]
    have ha : 4 * (B * B) * q0 = B * B * (4 * q0) := by
      rw [Nat.mul_comm 4 (B * B), Nat.mul_assoc]
    have hb : 4 * (B * B) * (B * q1) = B * B * B * (4 * q1) := by
      rw [Nat.mul_comm 4 (B * B), Nat.mul_assoc (B * B) 4 (B * q1),
        ← Nat.mul_assoc 4 B q1, Nat.mul_comm 4 B, Nat.mul_assoc B 4 q1, ← Nat.mul_assoc]
    rw [ha, hb]
  rw [h5q, hmul4, hq]
  have hsum : (p0 + fq0) + (B * p1 + B * fq1 + B * pc0) + (B * B * p2 + B * B * pc1) +
      (B * B * B * p3 + B * B * B * pc2) =
    (an0 + B * pc0) + (B * an1 + B * B * pc1) + (B * B * an2 + B * B * q0s2 + B * B * B * pc2) +
      (B * B * B * q0hi + B * B * B * (4 * q1)) := by
    rw [hp0, h1, h2, h3]
  omega

private theorem sub_5q_of_add_5q (P5 pVal anVal qVal : Nat)
    (h : pVal + 5 * qVal = anVal + (P5 + 5) * qVal) :
    pVal = anVal + P5 * qVal := by
  rw [Nat.add_mul] at h
  omega

private theorem combine_5q (B q0 q1 q0s2 q0hi fq0 fq1 fqc0 : Nat)
    (hq0_4 : 4 * q0 = q0s2 + B * q0hi)
    (hfq0 : q0 + q0s2 = fq0 + B * fqc0)
    (hfq1 : q1 + (q0hi + 4 * q1) + fqc0 = fq1) :
    5 * (q0 + B * q1) = fq0 + B * fq1 := by
  have h1 := congrArg (B * ·) hfq1
  simp only [Nat.mul_add] at h1
  have h4 : B * (4 * q1) = 4 * (B * q1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm B 4, Nat.mul_assoc]
  rw [h4] at h1
  have h2 : 5 * (q0 + B * q1) = q0 + 4 * q0 + (B * q1 + 4 * (B * q1)) := by
    rw [Nat.mul_add]; omega
  rw [h2, hq0_4]
  omega

private theorem combine_preadd_limbs (B a0 a1 a2 b0 b1 sc ps0 pc0s1 pc0hi s0 ac0hi ps1 pc1s1 pc1hi s1 ac1hi s2 : Nat)
    (hcsa0 : a0 + b0 + 5 * sc = ps0 + pc0s1 + B * pc0hi)
    (hadd0 : ps0 + pc0s1 = s0 + B * ac0hi)
    (hcsa1 : a1 + b1 + pc0hi = ps1 + pc1s1 + B * pc1hi)
    (hadd1 : ps1 + pc1s1 + ac0hi = s1 + B * ac1hi)
    (hadd2 : a2 + (1 + ac1hi) + pc1hi = s2 + 4 * sc) :
    (a0 + B * a1 + B * B * a2) + (b0 + B * b1 + B * B * 1) + 5 * sc =
      (s0 + B * s1 + B * B * s2) + (4 * (B * B)) * sc := by
  have h0 : a0 + b0 + 5 * sc = s0 + B * ac0hi + B * pc0hi := by omega
  have h1_0 : a1 + b1 + pc0hi + ac0hi = s1 + B * ac1hi + B * pc1hi := by omega
  have h1 : B * a1 + B * b1 + B * pc0hi + B * ac0hi = B * s1 + B * B * ac1hi + B * B * pc1hi := by
    have := congrArg (B * ·) h1_0
    simp only [Nat.mul_add, ← Nat.mul_assoc] at this
    exact this
  have h2 : B * B * a2 + B * B * 1 + B * B * ac1hi + B * B * pc1hi = B * B * s2 + B * B * (4 * sc) := by
    have := congrArg (B * B * ·) hadd2
    simp only [Nat.mul_add] at this
    omega
  have h4 : (4 * (B * B)) * sc = B * B * (4 * sc) := by
    rw [Nat.mul_comm 4 (B * B), Nat.mul_assoc]
  rw [h4]
  omega

private theorem combine_canon_limbs (B af0 af1 af2 u0 u1 u2 uc0 uc1 : Nat)
    (hu0 : af0 + 5 = u0 + B * uc0)
    (hu1 : af1 + uc0 = u1 + B * uc1)
    (hu2 : af2 + uc1 = u2) :
    (af0 + B * af1 + B * B * af2) + 5 = u0 + B * u1 + B * B * u2 := by
  have h1 : B * af1 + B * uc0 = B * u1 + B * B * uc1 := by
    have := congrArg (B * ·) hu1
    simp only [Nat.mul_add, ← Nat.mul_assoc] at this
    exact this
  have h2 : B * B * af2 + B * B * uc1 = B * B * u2 := by
    have := congrArg (B * B * ·) hu2
    simp only [Nat.mul_add] at this
    exact this
  omega

private theorem val3_lt_4BB (B x0 x1 x2 : Nat) (h0 : x0 < B) (h1 : x1 < B) (h2 : x2 < 4) :
    x0 + B * x1 + B * B * x2 < 4 * (B * B) := by
  have h1' : B * x1 + B ≤ B * B := by
    have := Nat.mul_le_mul_left B (show x1 + 1 ≤ B by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  have h2' : B * B * x2 + B * B ≤ B * B * 4 := by
    have := Nat.mul_le_mul_left (B * B) (show x2 + 1 ≤ 4 by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  rw [Nat.mul_comm 4 (B * B)]
  omega

/-- Equation B (`14` rows): `prod + 5 * q = acc_next + 2^130 * q` with `q < 2^124`, `acc_next < 2^130`,
starting at word offset `base`:
* `base + 0..3`: `p[0..3]`
* `base + 4..5`: `q[0..1]`
* `base + 6..7`: `fq[0..1]`
* `base + 8`: `fqc0`
* `base + 9..11`: `an[0..2]`
* `base + 12..14`: `pc[0..2]`. -/
def poly1305ReduceRows (base : Nat) : List WordAndRow :=
  let p0 := base;     let p1 := base + 1; let p2 := base + 2; let p3 := base + 3
  let q0 := base + 4; let q1 := base + 5
  let fq0 := base + 6; let fq1 := base + 7; let fqc0 := base + 8
  let an0 := base + 9; let an1 := base + 10; let an2 := base + 11
  let pc0 := base + 12; let pc1 := base + 13; let pc2 := base + 14

  let bFq1 := (WordLin.shift q0 (.srl 62)).xorC (WordLin.shift q1 (.sll 2))
  let kFq1Srl1 :=
    (((WordLin.shift q1 (.srl 1)).xorC (WordLin.shift q0 (.srl 63))).xorC
      (WordLin.shift q1 (.sll 1))).xorC (WordLin.shift fq1 (.srl 1))
  let lhs2 := (WordLin.word an2).xorC (WordLin.shift q0 (.sll 2))
  let lhs3 := (WordLin.shift q0 (.srl 62)).xorC (WordLin.shift q1 (.sll 2))
  let kP3Srl1 :=
    ((WordLin.shift p3 (.srl 1)).xorC (WordLin.shift q0 (.srl 63))).xorC
      (WordLin.shift q1 (.sll 1))

  [WordAndRow.linearZero (WordLin.shift q1 (.srl 60))] ++
  add64CarryRows (WordLin.word q0) (WordLin.shift q0 (.sll 2)) WordLin.zero (WordLin.word fq0) fqc0 ++
  add64CarryFreeNoOvfRows (WordLin.word q1) bFq1 (WordLin.shift fqc0 (.srl 63)) (WordLin.word fq1) kFq1Srl1 ++
  [WordAndRow.linearZero (WordLin.shift an2 (.srl 2))] ++
  add64CarryRows (WordLin.word p0) (WordLin.word fq0) WordLin.zero (WordLin.word an0) pc0 ++
  add64CarryRows (WordLin.word p1) (WordLin.word fq1) (WordLin.shift pc0 (.srl 63)) (WordLin.word an1) pc1 ++
  add64CarryRows (WordLin.word p2) WordLin.zero (WordLin.shift pc1 (.srl 63)) lhs2 pc2 ++
  add64CarryFreeNoOvfRows (WordLin.word p3) WordLin.zero (WordLin.shift pc2 (.srl 63)) lhs3 kP3Srl1

/-- Soundness of `poly1305ReduceRows`: proves `q < 2^124`, `an < 2^130`, and
`prod = an + poly1305P * q`, hence `an % poly1305P = prod % poly1305P`. -/
theorem poly1305ReduceRows_sound (base : Nat) (w : Nat → BitVec 64)
    (hsat : ∀ r ∈ poly1305ReduceRows base, r.Sat w) :
    val2 (w (base + 4)) (w (base + 5)) < 2 ^ 124 ∧
    val3 (w (base + 9)) (w (base + 10)) (w (base + 11)) < 2 ^ 130 ∧
    val4 (w base) (w (base + 1)) (w (base + 2)) (w (base + 3)) =
      val3 (w (base + 9)) (w (base + 10)) (w (base + 11)) +
        poly1305P * val2 (w (base + 4)) (w (base + 5)) ∧
    val3 (w (base + 9)) (w (base + 10)) (w (base + 11)) % poly1305P =
      val4 (w base) (w (base + 1)) (w (base + 2)) (w (base + 3)) % poly1305P := by
  have hmem : ∀ r, r ∈ poly1305ReduceRows base → r.Sat w := hsat
  -- 1. `q1 < 2^60`
  have hq1_srl : (w (base + 5)) >>> 60 = 0#64 := by
    have h := hmem (WordAndRow.linearZero (WordLin.shift (base + 5) (.srl 60)))
      (by simp [poly1305ReduceRows])
    rw [WordAndRow.sat_linearZero_iff, WordLin.eval_shift, eval_srl_lt 60 60 rfl (by decide)] at h
    exact h
  have hq1_lt : (w (base + 5)).toNat < 2 ^ 60 := srl_eq_zero_lt hq1_srl
  obtain ⟨hbFq1_nat, hq0_mul4, hbFq1_srl1⟩ := q_decomp_helpers (q0 := w (base + 4)) hq1_lt
  -- 2. `fq0` carry add
  have hfq0 := add64_carry_sound (w := w) (a := WordLin.word (base + 4))
    (b := WordLin.shift (base + 4) (.sll 2)) (cinBit0 := WordLin.zero)
    (sum := WordLin.word (base + 6)) (carryW := base + 8)
    (by simp) (fun r hr => hmem r (by unfold poly1305ReduceRows; simp [hr]))
  simp only [WordLin.eval_word, WordLin.eval_shift, WordLin.eval_zero,
    eval_sll_lt 2 2 rfl (by decide), BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at hfq0
  -- 3. `fq1` carry-free no-ovf add
  have hksrl_fq1 :
      ((((WordLin.shift (base + 5) (.srl 1)).xorC (WordLin.shift (base + 4) (.srl 63))).xorC
        (WordLin.shift (base + 5) (.sll 1))).xorC (WordLin.shift (base + 7) (.srl 1))).eval w =
      ((WordLin.word (base + 5)).eval w ^^^
        ((WordLin.shift (base + 4) (.srl 62)).xorC (WordLin.shift (base + 5) (.sll 2))).eval w ^^^
        (WordLin.word (base + 7)).eval w) >>> 1 := by
    simp only [WordLin.eval_xorC, WordLin.eval_shift, WordLin.eval_word,
      eval_srl_lt 1 1 rfl (by decide), eval_sll_lt 1 1 rfl (by decide),
      eval_sll_lt 2 2 rfl (by decide), eval_srl_lt 62 62 rfl (by decide),
      eval_srl_lt 63 63 rfl (by decide)]
    rw [BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_xor_distrib, hbFq1_srl1]
    simp only [BitVec.xor_assoc]
  have hfq1 := add64_carry_free_no_ovf_sound (w := w)
    (a := WordLin.word (base + 5))
    (b := (WordLin.shift (base + 4) (.srl 62)).xorC (WordLin.shift (base + 5) (.sll 2)))
    (cinBit0 := WordLin.shift (base + 8) (.srl 63))
    (sum := WordLin.word (base + 7))
    (kSrl1 := (((WordLin.shift (base + 5) (.srl 1)).xorC (WordLin.shift (base + 4) (.srl 63))).xorC
        (WordLin.shift (base + 5) (.sll 1))).xorC (WordLin.shift (base + 7) (.srl 1)))
    (by rw [WordLin.eval_shift, eval_srl_lt 63 63 rfl (by decide)]; exact srl63_lt2 _)
    hksrl_fq1
    (fun r hr => hmem r (by unfold poly1305ReduceRows; simp [hr]))
  simp only [WordLin.eval_word, WordLin.eval_xorC, WordLin.eval_shift,
    eval_sll_lt 2 2 rfl (by decide), eval_srl_lt 62 62 rfl (by decide),
    eval_srl_lt 63 63 rfl (by decide), hbFq1_nat] at hfq1
  -- Combine `5 * q = fq`
  have h5q : 5 * val2 (w (base + 4)) (w (base + 5)) = val2 (w (base + 6)) (w (base + 7)) :=
    combine_5q (2 ^ 64) _ _ _ _ _ _ _ hq0_mul4 hfq0 hfq1
  -- 4. `an2 < 4`
  have han2_srl : (w (base + 11)) >>> 2 = 0#64 := by
    have h := hmem (WordAndRow.linearZero (WordLin.shift (base + 11) (.srl 2)))
      (by simp [poly1305ReduceRows])
    rw [WordAndRow.sat_linearZero_iff, WordLin.eval_shift, eval_srl_lt 2 2 rfl (by decide)] at h
    exact h
  have han2_lt : (w (base + 11)).toNat < 4 := srl_eq_zero_lt han2_srl
  -- 5. Limb 0
  have hp0 := add64_carry_sound (w := w)
    (a := WordLin.word base) (b := WordLin.word (base + 6)) (cinBit0 := WordLin.zero)
    (sum := WordLin.word (base + 9)) (carryW := base + 12)
    (by simp) (fun r hr => hmem r (by unfold poly1305ReduceRows; simp [hr]))
  simp only [WordLin.eval_word, WordLin.eval_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at hp0
  -- 6. Limb 1
  have hp1 := add64_carry_sound (w := w)
    (a := WordLin.word (base + 1)) (b := WordLin.word (base + 7))
    (cinBit0 := WordLin.shift (base + 12) (.srl 63))
    (sum := WordLin.word (base + 10)) (carryW := base + 13)
    (by rw [WordLin.eval_shift, eval_srl_lt 63 63 rfl (by decide)]; exact srl63_lt2 _)
    (fun r hr => hmem r (by unfold poly1305ReduceRows; simp [hr]))
  simp only [WordLin.eval_word, WordLin.eval_shift, eval_srl_lt 63 63 rfl (by decide)] at hp1
  -- 7. Limb 2
  have hp2 := add64_carry_sound (w := w)
    (a := WordLin.word (base + 2)) (b := WordLin.zero)
    (cinBit0 := WordLin.shift (base + 13) (.srl 63))
    (sum := (WordLin.word (base + 11)).xorC (WordLin.shift (base + 4) (.sll 2)))
    (carryW := base + 14)
    (by rw [WordLin.eval_shift, eval_srl_lt 63 63 rfl (by decide)]; exact srl63_lt2 _)
    (fun r hr => hmem r (by unfold poly1305ReduceRows; simp [hr]))
  simp only [WordLin.eval_word, WordLin.eval_zero, WordLin.eval_xorC, WordLin.eval_shift,
    eval_sll_lt 2 2 rfl (by decide), eval_srl_lt 63 63 rfl (by decide),
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, an2_xor_q0_sll2_toNat han2_lt] at hp2
  -- 8. Limb 3
  have hksrl_p3 :
      (((WordLin.shift (base + 3) (.srl 1)).xorC (WordLin.shift (base + 4) (.srl 63))).xorC
        (WordLin.shift (base + 5) (.sll 1))).eval w =
      ((WordLin.word (base + 3)).eval w ^^^ WordLin.zero.eval w ^^^
        ((WordLin.shift (base + 4) (.srl 62)).xorC (WordLin.shift (base + 5) (.sll 2))).eval w) >>> 1 := by
    simp only [WordLin.eval_xorC, WordLin.eval_shift, WordLin.eval_word, WordLin.eval_zero,
      eval_srl_lt 1 1 rfl (by decide), eval_sll_lt 1 1 rfl (by decide),
      eval_sll_lt 2 2 rfl (by decide), eval_srl_lt 62 62 rfl (by decide),
      eval_srl_lt 63 63 rfl (by decide), BitVec.xor_zero]
    rw [BitVec.ushiftRight_xor_distrib, hbFq1_srl1, BitVec.xor_assoc]
  have hp3 := add64_carry_free_no_ovf_sound (w := w)
    (a := WordLin.word (base + 3)) (b := WordLin.zero)
    (cinBit0 := WordLin.shift (base + 14) (.srl 63))
    (sum := (WordLin.shift (base + 4) (.srl 62)).xorC (WordLin.shift (base + 5) (.sll 2)))
    (kSrl1 := ((WordLin.shift (base + 3) (.srl 1)).xorC (WordLin.shift (base + 4) (.srl 63))).xorC
        (WordLin.shift (base + 5) (.sll 1)))
    (by rw [WordLin.eval_shift, eval_srl_lt 63 63 rfl (by decide)]; exact srl63_lt2 _)
    hksrl_p3
    (fun r hr => hmem r (by unfold poly1305ReduceRows; simp [hr]))
  simp only [WordLin.eval_word, WordLin.eval_zero, WordLin.eval_xorC, WordLin.eval_shift,
    eval_sll_lt 2 2 rfl (by decide), eval_srl_lt 62 62 rfl (by decide),
    eval_srl_lt 63 63 rfl (by decide), BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, hbFq1_nat] at hp3
  -- Assemble all four results
  have hq_lt : val2 (w (base + 4)) (w (base + 5)) < 2 ^ 124 := by
    unfold val2
    have h0 : (w (base + 4)).toNat < 2 ^ 64 := (w (base + 4)).isLt
    have h1 : 2 ^ 64 * (w (base + 5)).toNat + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 60 := by
      have := Nat.mul_le_mul_left (2 ^ 64) (show (w (base + 5)).toNat + 1 ≤ 2 ^ 60 by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    have hpow : 2 ^ 64 * 2 ^ 60 = 2 ^ 124 := by decide
    rw [hpow] at h1
    omega
  have han_lt : val3 (w (base + 9)) (w (base + 10)) (w (base + 11)) < 2 ^ 130 := by
    unfold val3
    have h128 : (2 ^ 64) * (2 ^ 64) = 2 ^ 128 := by decide
    have h130 : 4 * (2 ^ 128) = 2 ^ 130 := by decide
    have hlt := val3_lt_4BB (2 ^ 64) (w (base + 9)).toNat (w (base + 10)).toNat (w (base + 11)).toNat
      (w (base + 9)).isLt (w (base + 10)).isLt han2_lt
    rw [h128, h130] at hlt
    exact hlt
  have heq : val4 (w base) (w (base + 1)) (w (base + 2)) (w (base + 3)) =
      val3 (w (base + 9)) (w (base + 10)) (w (base + 11)) +
        poly1305P * val2 (w (base + 4)) (w (base + 5)) := by
    have hcomb := combine_reduce_limbs (2 ^ 64)
      (w base).toNat (w (base + 1)).toNat (w (base + 2)).toNat (w (base + 3)).toNat
      (w (base + 4)).toNat (w (base + 5)).toNat ((w (base + 4)) <<< 2).toNat ((w (base + 4)) >>> 62).toNat
      (w (base + 6)).toNat (w (base + 7)).toNat
      (w (base + 9)).toNat (w (base + 10)).toNat (w (base + 11)).toNat
      ((w (base + 12)) >>> 63).toNat ((w (base + 13)) >>> 63).toNat ((w (base + 14)) >>> 63).toNat
      h5q hq0_mul4 hp0 hp1 hp2 hp3
    have h128 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    have h192 : 2 ^ 64 * 2 ^ 64 * 2 ^ 64 = 2 ^ 192 := by decide
    have h130 : 4 * (2 ^ 64 * 2 ^ 64) = poly1305P + 5 := by decide
    rw [h192, h130, h128] at hcomb
    exact sub_5q_of_add_5q poly1305P _ _ _ hcomb
  refine ⟨hq_lt, han_lt, heq, ?_⟩
  rw [heq, Nat.add_mul_mod_self_left]

/-- **Gadget 3 (`poly1305_step0.wprog`)**: 15 words, 14 rows (Equation B for step 0 where `acc_0 = 0`). -/
def poly1305Step0Prog : WordProg :=
  ⟨15, poly1305ReduceRows 0⟩

/-- Soundness of `poly1305Step0Prog`. -/
theorem poly1305Step0_sound (w : Nat → BitVec 64) (hsat : poly1305Step0Prog.Sat w) :
    val2 (w 4) (w 5) < 2 ^ 124 ∧
    val3 (w 9) (w 10) (w 11) < 2 ^ 130 ∧
    val4 (w 0) (w 1) (w 2) (w 3) = val3 (w 9) (w 10) (w 11) + poly1305P * val2 (w 4) (w 5) ∧
    val3 (w 9) (w 10) (w 11) % poly1305P = val4 (w 0) (w 1) (w 2) (w 3) % poly1305P :=
  poly1305ReduceRows_sound 0 w hsat

/-! ### Data-Independent Poly1305 Step (`poly1305_step.wprog`, Equation A + Equation B) -/

private theorem bool_word_of_and_not1 {x : BitVec 64} (h : x &&& ~~~1#64 = 0#64) :
    x = 0#64 ∨ x = 1#64 := by
  cases hb0 : x.getLsbD 0
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => simpa using hb0
    | succ j =>
      have h' := congrArg (fun v => v.getLsbD (j + 1)) h
      have h1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
        simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
        simp [hdiv]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, h1,
        Bool.not_false, Bool.and_true, BitVec.getLsbD_zero] at h'
      rw [h', BitVec.getLsbD_zero]
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => simpa using hb0
    | succ j =>
      have h' := congrArg (fun v => v.getLsbD (j + 1)) h
      have h1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
        simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
        simp [hdiv]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, h1,
        Bool.not_false, Bool.and_true, BitVec.getLsbD_zero] at h'
      rw [h', h1]

private theorem preadd_bool_helpers {sc b1 sum2 : BitVec 64}
    (hsc : sc = 0#64 ∨ sc = 1#64) (hb1 : b1 = 0#64 ∨ b1 = 1#64) (hsum2 : sum2.toNat < 4) :
    (sc ^^^ (sc <<< 2)).toNat = 5 * sc.toNat ∧
    (1#64 ^^^ b1 ^^^ (b1 <<< 1)).toNat = 1 + b1.toNat ∧
    (1#64 ^^^ b1 ^^^ (b1 <<< 1)) >>> 1 = b1 ∧
    (sum2 ^^^ (sc <<< 2)).toNat = sum2.toNat + 4 * sc.toNat ∧
    (sum2 ^^^ (sc <<< 2)) >>> 1 = (sum2 >>> 1) ^^^ (sc <<< 1) := by
  have hsc_5 : (sc ^^^ (sc <<< 2)).toNat = 5 * sc.toNat := by
    rcases hsc with rfl | rfl <;> decide
  have hb1_add : (1#64 ^^^ b1 ^^^ (b1 <<< 1)).toNat = 1 + b1.toNat := by
    rcases hb1 with rfl | rfl <;> decide
  have hb1_srl : (1#64 ^^^ b1 ^^^ (b1 <<< 1)) >>> 1 = b1 := by
    rcases hb1 with rfl | rfl <;> decide
  have hsum2_ext : (sum2 ^^^ (sc <<< 2)).toNat = sum2.toNat + 4 * sc.toNat := by
    rcases hsc with rfl | rfl
    · simp
    · have hdisj : sum2 &&& (1#64 <<< 2) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases h2 : i = 2
        · subst h2
          have hz : sum2.getLsbD 2 = false := by
            rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
            have : sum2.toNat / 2 ^ 2 = 0 := Nat.div_eq_of_lt (by omega)
            simp [this]
          rw [hz, Bool.false_and]
        · have h1 : ((1#64 : BitVec 64) <<< 2).getLsbD i = false := by
            have heq : ((1#64 : BitVec 64) <<< 2) = 4#64 := by decide
            rw [heq, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
            rcases (by omega : i = 0 ∨ i = 1 ∨ 3 ≤ i) with rfl | rfl | h3
            · decide
            · decide
            · have hpow : 8 ≤ 2 ^ i := by
                have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h3
                simpa using this
              have : 4 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
              simp [this]
          rw [h1, Bool.and_false]
      rw [bitvec_xor_toNat_of_and_zero hdisj]
      have h4 : ((1#64 : BitVec 64) <<< 2).toNat = 4 := by decide
      have h1 : (1#64 : BitVec 64).toNat = 1 := by decide
      rw [h4, h1]
  have hsum2_srl : (sum2 ^^^ (sc <<< 2)) >>> 1 = (sum2 >>> 1) ^^^ (sc <<< 1) := by
    rw [BitVec.ushiftRight_xor_distrib]
    congr 1
    rcases hsc with rfl | rfl <;> decide
  exact ⟨hsc_5, hb1_add, hb1_srl, hsum2_ext, hsum2_srl⟩

/-- Equation A (`11` rows): data-independent 3-operand CSA pre-addition
`acc + blk + 5 * sc = sum + 2^130 * sc` with `sc ∈ {0, 1}`, `sum < 2^130`
(`blk = blk0 + 2^64 * blk1 + 2^128 * 1`):
* `0..2`: `acc[0..2]`
* `3..4`: `blk[0..1]`
* `5`: `sc` (`sc ∈ {0, 1}`)
* `6`: `pc0` (`maj(acc[0], blk[0], 5 * sc)`)
* `7`: `ac0`
* `8`: `pc1` (`maj(acc[1], blk[1], pc0 >>> 63)`)
* `9`: `ac1`
* `10`: `ac1Bit` (`ac1 >>> 63`)
* `11..13`: `sum[0..2]`. -/
def poly1305PreAddRows : List WordAndRow :=
  let m5 := (WordLin.word 5).xorC (WordLin.shift 5 (.sll 2))
  let ps0 := ((WordLin.word 0).xorC (WordLin.word 3)).xorC m5
  let u1 := WordLin.shift 6 (.srl 63)
  let ps1 := ((WordLin.word 1).xorC (WordLin.word 4)).xorC u1
  let b2 := ((WordLin.const 1#64).xorC (WordLin.word 10)).xorC (WordLin.shift 10 (.sll 1))
  let sum2Ext := (WordLin.word 13).xorC (WordLin.shift 5 (.sll 2))
  let k2Srl1 :=
    (((WordLin.shift 2 (.srl 1)).xorC (WordLin.word 10)).xorC
      (WordLin.shift 13 (.srl 1))).xorC (WordLin.shift 5 (.sll 1))

  [ ⟨WordLin.word 5, WordLin.const (~~~1#64), WordLin.zero⟩,
    csa64Row (WordLin.word 0) (WordLin.word 3) m5 6 ] ++
  add64CarryRows ps0 (WordLin.shift 6 (.sll 1)) WordLin.zero (WordLin.word 11) 7 ++
  [ csa64Row (WordLin.word 1) (WordLin.word 4) u1 8 ] ++
  add64CarryRows ps1 (WordLin.shift 8 (.sll 1)) (WordLin.shift 7 (.srl 63)) (WordLin.word 12) 9 ++
  [ WordAndRow.linearZero ((WordLin.word 10).xorC (WordLin.shift 9 (.srl 63))),
    WordAndRow.linearZero (WordLin.shift 13 (.srl 2)) ] ++
  add64CarryFreeNoOvfRows (WordLin.word 2) b2 (WordLin.shift 8 (.srl 63)) sum2Ext k2Srl1

/-- **Gadget 4 (`poly1305_step.wprog`)**: 29 words, 25 rows (Equation A + Equation B). -/
def poly1305StepProg : WordProg :=
  ⟨29, poly1305PreAddRows ++ poly1305ReduceRows 14⟩

/-- Soundness of `poly1305StepProg` (Equation A + Equation B):
proves `sc ∈ {0, 1}`, `sum < 2^130`, `acc + blk + 5 * sc = sum + 2^130 * sc`
(so `sum ≡ acc + blk (mod 2^130 - 5)`), `q < 2^124`, `acc_next < 2^130`, and
`prod = acc_next + (2^130 - 5) * q` (so `acc_next ≡ prod (mod 2^130 - 5)`).
In particular, whenever `IntMul130` binds `prod = sum * r`,
`acc_next % (2^130 - 5) = ((acc + blk) * r) % (2^130 - 5)`. -/
theorem poly1305_mod1305_step_sound (w : Nat → BitVec 64) (hsat : poly1305StepProg.Sat w) :
    let acc := val3 (w 0) (w 1) (w 2)
    let blk := val3 (w 3) (w 4) 1#64
    let sum := val3 (w 11) (w 12) (w 13)
    let prod := val4 (w 14) (w 15) (w 16) (w 17)
    let q := val2 (w 18) (w 19)
    let an := val3 (w 23) (w 24) (w 25)
    ((w 5 = 0#64 ∨ w 5 = 1#64) ∧
     sum < 2 ^ 130 ∧
     acc + blk + 5 * (w 5).toNat = sum + 2 ^ 130 * (w 5).toNat ∧
     sum % poly1305P = (acc + blk) % poly1305P) ∧
    (q < 2 ^ 124 ∧
     an < 2 ^ 130 ∧
     prod = an + poly1305P * q ∧
     an % poly1305P = prod % poly1305P) ∧
    (∀ r : Nat, prod = sum * r → an % poly1305P = ((acc + blk) * r) % poly1305P) := by
  have hpre : ∀ r ∈ poly1305PreAddRows, r.Sat w :=
    fun r hr => hsat r (List.mem_append_left _ hr)
  have hred : ∀ r ∈ poly1305ReduceRows 14, r.Sat w :=
    fun r hr => hsat r (List.mem_append_right _ hr)
  have hB := poly1305ReduceRows_sound 14 w hred
  -- 1. `sc ∈ {0, 1}`
  have hsc_row : w 5 &&& ~~~1#64 = 0#64 := by
    have h := hpre ⟨WordLin.word 5, WordLin.const (~~~1#64), WordLin.zero⟩
      (by simp [poly1305PreAddRows])
    rw [WordAndRow.sat_iff] at h
    simpa only [WordLin.eval_word, WordLin.eval_const, WordLin.eval_zero] using h
  have hsc : w 5 = 0#64 ∨ w 5 = 1#64 := bool_word_of_and_not1 hsc_row
  -- 2. `ac1Bit = ac1 >>> 63`
  have hac1Bit_eq : w 10 = (w 9) >>> 63 := by
    have h := hpre (WordAndRow.linearZero ((WordLin.word 10).xorC (WordLin.shift 9 (.srl 63))))
      (by simp [poly1305PreAddRows])
    rw [WordAndRow.sat_linearZero_iff, WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_shift,
      eval_srl_lt 63 63 rfl (by decide)] at h
    exact (bitvec_xor_eq_zero_iff _ _).mp h
  have hac1Bit_bool : w 10 = 0#64 ∨ w 10 = 1#64 := by
    rw [hac1Bit_eq]
    have hlt := srl63_lt2 (w 9)
    have hnat : ((w 9) >>> 63).toNat = 0 ∨ ((w 9) >>> 63).toNat = 1 := by omega
    rcases hnat with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h1
  -- 3. `sum[2] < 4`
  have hsum2_srl : (w 13) >>> 2 = 0#64 := by
    have h := hpre (WordAndRow.linearZero (WordLin.shift 13 (.srl 2)))
      (by simp [poly1305PreAddRows])
    rw [WordAndRow.sat_linearZero_iff, WordLin.eval_shift, eval_srl_lt 2 2 rfl (by decide)] at h
    exact h
  have hsum2_lt : (w 13).toNat < 4 := srl_eq_zero_lt hsum2_srl
  obtain ⟨hm5_nat, hb2_nat, hb2_srl, hsum2Ext_nat, hsum2Ext_srl⟩ :=
    preadd_bool_helpers hsc hac1Bit_bool hsum2_lt
  -- 4. Limb 0 CSA + carry add
  let m5 := (WordLin.word 5).xorC (WordLin.shift 5 (.sll 2))
  let ps0 := ((WordLin.word 0).xorC (WordLin.word 3)).xorC m5
  have hcsa0 := csa64_sound (w := w) (a := WordLin.word 0) (b := WordLin.word 3) (m := m5) (pcW := 6)
    (hpre (csa64Row (WordLin.word 0) (WordLin.word 3) m5 6) (by simp [poly1305PreAddRows, m5]))
  simp only [m5, WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_shift,
    eval_sll_lt 2 2 rfl (by decide), hm5_nat] at hcsa0
  have hadd0 := add64_carry_sound (w := w) (a := ps0) (b := WordLin.shift 6 (.sll 1))
    (cinBit0 := WordLin.zero) (sum := WordLin.word 11) (carryW := 7)
    (by simp) (fun r hr => hpre r (by unfold poly1305PreAddRows; simp [ps0, m5, hr]))
  simp only [ps0, m5, WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_shift, WordLin.eval_zero,
    eval_sll_lt 1 1 rfl (by decide), eval_sll_lt 2 2 rfl (by decide),
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at hadd0
  -- 5. Limb 1 CSA + carry add
  let u1 := WordLin.shift 6 (.srl 63)
  let ps1 := ((WordLin.word 1).xorC (WordLin.word 4)).xorC u1
  have hcsa1 := csa64_sound (w := w) (a := WordLin.word 1) (b := WordLin.word 4) (m := u1) (pcW := 8)
    (hpre (csa64Row (WordLin.word 1) (WordLin.word 4) u1 8) (by simp [poly1305PreAddRows, u1]))
  simp only [u1, WordLin.eval_word, WordLin.eval_shift, eval_srl_lt 63 63 rfl (by decide)] at hcsa1
  have hadd1 := add64_carry_sound (w := w) (a := ps1) (b := WordLin.shift 8 (.sll 1))
    (cinBit0 := WordLin.shift 7 (.srl 63)) (sum := WordLin.word 12) (carryW := 9)
    (by rw [WordLin.eval_shift, eval_srl_lt 63 63 rfl (by decide)]; exact srl63_lt2 _)
    (fun r hr => hpre r (by unfold poly1305PreAddRows; simp [ps1, u1, hr]))
  simp only [ps1, u1, WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_shift,
    eval_sll_lt 1 1 rfl (by decide), eval_srl_lt 63 63 rfl (by decide)] at hadd1
  -- 6. Limb 2 carry-free no-ovf add
  let b2 := ((WordLin.const 1#64).xorC (WordLin.word 10)).xorC (WordLin.shift 10 (.sll 1))
  let sum2Ext := (WordLin.word 13).xorC (WordLin.shift 5 (.sll 2))
  let k2Srl1 :=
    (((WordLin.shift 2 (.srl 1)).xorC (WordLin.word 10)).xorC
      (WordLin.shift 13 (.srl 1))).xorC (WordLin.shift 5 (.sll 1))
  have hksrl2 : k2Srl1.eval w = ((WordLin.word 2).eval w ^^^ b2.eval w ^^^ sum2Ext.eval w) >>> 1 := by
    simp only [k2Srl1, b2, sum2Ext, WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_const,
      WordLin.eval_shift, eval_srl_lt 1 1 rfl (by decide),
      eval_sll_lt 1 1 rfl (by decide), eval_sll_lt 2 2 rfl (by decide)]
    rw [BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_xor_distrib, hb2_srl, hsum2Ext_srl]
    simp only [BitVec.xor_assoc]
  have hadd2 := add64_carry_free_no_ovf_sound (w := w)
    (a := WordLin.word 2) (b := b2) (cinBit0 := WordLin.shift 8 (.srl 63))
    (sum := sum2Ext) (kSrl1 := k2Srl1)
    (by rw [WordLin.eval_shift, eval_srl_lt 63 63 rfl (by decide)]; exact srl63_lt2 _)
    hksrl2
    (fun r hr => hpre r (by unfold poly1305PreAddRows; simp [b2, sum2Ext, k2Srl1, hr]))
  simp only [b2, sum2Ext, WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_const,
    WordLin.eval_shift, eval_sll_lt 1 1 rfl (by decide), eval_sll_lt 2 2 rfl (by decide),
    eval_srl_lt 63 63 rfl (by decide)] at hadd2
  rw [hb2_nat, hsum2Ext_nat, hac1Bit_eq] at hadd2
  -- Combine limbs 0, 1, 2
  have hsum_lt : val3 (w 11) (w 12) (w 13) < 2 ^ 130 := by
    unfold val3
    have h128 : (2 ^ 64) * (2 ^ 64) = 2 ^ 128 := by decide
    have h130 : 4 * (2 ^ 128) = 2 ^ 130 := by decide
    have hlt := val3_lt_4BB (2 ^ 64) (w 11).toNat (w 12).toNat (w 13).toNat
      (w 11).isLt (w 12).isLt hsum2_lt
    rw [h128, h130] at hlt
    exact hlt
  have hEqA : val3 (w 0) (w 1) (w 2) + val3 (w 3) (w 4) 1#64 + 5 * (w 5).toNat =
      val3 (w 11) (w 12) (w 13) + 2 ^ 130 * (w 5).toNat := by
    have hcomb := combine_preadd_limbs (2 ^ 64)
      (w 0).toNat (w 1).toNat (w 2).toNat (w 3).toNat (w 4).toNat (w 5).toNat
      (w 0 ^^^ w 3 ^^^ (w 5 ^^^ w 5 <<< 2)).toNat (w 6 <<< 1).toNat (w 6 >>> 63).toNat
      (w 11).toNat (w 7 >>> 63).toNat
      (w 1 ^^^ w 4 ^^^ w 6 >>> 63).toNat (w 8 <<< 1).toNat (w 8 >>> 63).toNat
      (w 12).toNat (w 9 >>> 63).toNat (w 13).toNat
      hcsa0 hadd0 hcsa1 hadd1 hadd2
    have h128 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    have h130 : 4 * (2 ^ 64 * 2 ^ 64) = 2 ^ 130 := by decide
    have h1nat : (1#64 : BitVec 64).toNat = 1 := by decide
    rw [h130, h128] at hcomb
    unfold val3
    rw [h1nat]
    exact hcomb
  have hModA : val3 (w 11) (w 12) (w 13) % poly1305P =
      (val3 (w 0) (w 1) (w 2) + val3 (w 3) (w 4) 1#64) % poly1305P := by
    have h130 : 2 ^ 130 = poly1305P + 5 := by decide
    have hEqA' := hEqA
    rw [h130] at hEqA'
    have hrel := sub_5q_of_add_5q poly1305P _ _ _ hEqA'
    rw [hrel, Nat.add_mul_mod_self_left]
  refine ⟨⟨hsc, hsum_lt, hEqA, hModA⟩, hB, ?_⟩
  intro r hprod
  rw [hB.2.2.2, hprod, Nat.mul_mod, hModA, ← Nat.mul_mod]

/-! ### Final Canonical Check & Tag Addition (`poly1305_finalize.wprog`, Equation C + Equation D) -/

/-- **Gadget 5 (`poly1305_finalize.wprog`)**: 13 words, 10 rows.
* `0..2`: `af[0..2]` (final Poly1305 accumulator from last step's `an[0..2]`)
* `3..4`: `s[0..1]` (`otk[2..3]`, second half of ChaCha20 block 0)
* `5..7`: `canon_u[0..2]` (`af + 5`)
* `8..9`: `canon_uc[0..1]`
* `10..11`: `tag_words[0..1]` (`(af[0..1] + s[0..1]) mod 2^128`)
* `12`: `tag_tc0` (carry word of limb 0 of `af + s`). -/
def poly1305FinalizeProg : WordProg :=
  let kU2Srl1 := (WordLin.shift 2 (.srl 1)).xorC (WordLin.shift 7 (.srl 1))
  let eqC :=
    add64CarryRows (WordLin.word 0) (WordLin.const 5#64) WordLin.zero (WordLin.word 5) 8 ++
    add64CarryRows (WordLin.word 1) WordLin.zero (WordLin.shift 8 (.srl 63)) (WordLin.word 6) 9 ++
    add64CarryFreeNoOvfRows (WordLin.word 2) WordLin.zero (WordLin.shift 9 (.srl 63)) (WordLin.word 7) kU2Srl1 ++
    [WordAndRow.linearZero (WordLin.shift 7 (.srl 2))]
  let eqD :=
    add64CarryRows (WordLin.word 0) (WordLin.word 3) WordLin.zero (WordLin.word 10) 12 ++
    [add64ModRow 1 4 (WordLin.shift 12 (.srl 63)) 11]
  ⟨13, eqC ++ eqD⟩

/-- Soundness of `poly1305FinalizeProg`:
1. Strictly canonical final accumulator `val3 af < 2^130 - 5 = poly1305P`;
2. Exact RFC 8439 §2.5 128-bit tag addition `val2 tag = (val2 af[0..1] + val2 s) % 2^128`. -/
theorem poly1305Finalize_sound (w : Nat → BitVec 64) (hsat : poly1305FinalizeProg.Sat w) :
    val3 (w 0) (w 1) (w 2) < poly1305P ∧
    val2 (w 10) (w 11) = (val2 (w 0) (w 1) + val2 (w 3) (w 4)) % 2 ^ 128 := by
  have hmem : ∀ r, r ∈ poly1305FinalizeProg.rows → r.Sat w := hsat
  -- Equation C: `af + 5 = canon_u < 2^130`
  have hu0 := add64_carry_sound (w := w)
    (a := WordLin.word 0) (b := WordLin.const 5#64) (cinBit0 := WordLin.zero)
    (sum := WordLin.word 5) (carryW := 8)
    (by simp) (fun r hr => hmem r (by unfold poly1305FinalizeProg; simp [hr]))
  simp only [WordLin.eval_word, WordLin.eval_const, WordLin.eval_zero, BitVec.toNat_ofNat,
    Nat.zero_mod, Nat.add_zero, show (5 : Nat) % 2 ^ 64 = 5 by decide] at hu0
  have hu1 := add64_carry_sound (w := w)
    (a := WordLin.word 1) (b := WordLin.zero) (cinBit0 := WordLin.shift 8 (.srl 63))
    (sum := WordLin.word 6) (carryW := 9)
    (by rw [WordLin.eval_shift, eval_srl_lt 63 63 rfl (by decide)]; exact srl63_lt2 _)
    (fun r hr => hmem r (by unfold poly1305FinalizeProg; simp [hr]))
  simp only [WordLin.eval_word, WordLin.eval_zero, WordLin.eval_shift,
    eval_srl_lt 63 63 rfl (by decide), BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at hu1
  have hksrl_u2 :
      ((WordLin.shift 2 (.srl 1)).xorC (WordLin.shift 7 (.srl 1))).eval w =
      ((WordLin.word 2).eval w ^^^ WordLin.zero.eval w ^^^ (WordLin.word 7).eval w) >>> 1 := by
    simp only [WordLin.eval_xorC, WordLin.eval_shift, WordLin.eval_word, WordLin.eval_zero,
      eval_srl_lt 1 1 rfl (by decide), BitVec.xor_zero, BitVec.ushiftRight_xor_distrib]
  have hu2 := add64_carry_free_no_ovf_sound (w := w)
    (a := WordLin.word 2) (b := WordLin.zero) (cinBit0 := WordLin.shift 9 (.srl 63))
    (sum := WordLin.word 7) (kSrl1 := (WordLin.shift 2 (.srl 1)).xorC (WordLin.shift 7 (.srl 1)))
    (by rw [WordLin.eval_shift, eval_srl_lt 63 63 rfl (by decide)]; exact srl63_lt2 _)
    hksrl_u2
    (fun r hr => hmem r (by unfold poly1305FinalizeProg; simp [hr]))
  simp only [WordLin.eval_word, WordLin.eval_zero, WordLin.eval_shift,
    eval_srl_lt 63 63 rfl (by decide), BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at hu2
  have hu2_srl : (w 7) >>> 2 = 0#64 := by
    have h := hmem (WordAndRow.linearZero (WordLin.shift 7 (.srl 2)))
      (by simp [poly1305FinalizeProg])
    rw [WordAndRow.sat_linearZero_iff, WordLin.eval_shift, eval_srl_lt 2 2 rfl (by decide)] at h
    exact h
  have hu2_lt : (w 7).toNat < 4 := srl_eq_zero_lt hu2_srl
  have hcanon : val3 (w 0) (w 1) (w 2) < poly1305P := by
    have hcomb := combine_canon_limbs (2 ^ 64) (w 0).toNat (w 1).toNat (w 2).toNat
      (w 5).toNat (w 6).toNat (w 7).toNat ((w 8) >>> 63).toNat ((w 9) >>> 63).toNat
      hu0 hu1 hu2
    have hlt := val3_lt_4BB (2 ^ 64) (w 5).toNat (w 6).toNat (w 7).toNat
      (w 5).isLt (w 6).isLt hu2_lt
    have h128 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    have h130 : 4 * (2 ^ 64 * 2 ^ 64) = poly1305P + 5 := by decide
    rw [h130, h128] at hlt
    rw [h128] at hcomb
    unfold val3
    omega
  -- Equation D: `tag = (af[0..1] + s[0..1]) mod 2^128`
  have ht0 := add64_carry_sound (w := w)
    (a := WordLin.word 0) (b := WordLin.word 3) (cinBit0 := WordLin.zero)
    (sum := WordLin.word 10) (carryW := 12)
    (by simp) (fun r hr => hmem r (by unfold poly1305FinalizeProg; simp [hr]))
  simp only [WordLin.eval_word, WordLin.eval_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at ht0
  have ht1 := add64_mod_sound (w := w) (aW := 1) (bW := 4)
    (cinBit0 := WordLin.shift 12 (.srl 63)) (sumW := 11)
    (by rw [WordLin.eval_shift, eval_srl_lt 63 63 rfl (by decide)]; exact srl63_lt2 _)
    (hmem (add64ModRow 1 4 (WordLin.shift 12 (.srl 63)) 11) (by unfold poly1305FinalizeProg; simp))
  simp only [WordLin.eval_shift, eval_srl_lt 63 63 rfl (by decide)] at ht1
  have htag : val2 (w 10) (w 11) = (val2 (w 0) (w 1) + val2 (w 3) (w 4)) % 2 ^ 128 := by
    unfold val2
    have h10lt := (w 10).isLt
    have h11lt := (w 11).isLt
    have hpow128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
    have hq := Nat.div_add_mod ((w 1).toNat + (w 4).toNat + ((w 12) >>> 63).toNat) (2 ^ 64)
    have hq_mul : 2 ^ 64 * (w 1).toNat + 2 ^ 64 * (w 4).toNat + 2 ^ 64 * ((w 12) >>> 63).toNat =
        2 ^ 128 * (((w 1).toNat + (w 4).toNat + ((w 12) >>> 63).toNat) / 2 ^ 64) + 2 ^ 64 * (w 11).toNat := by
      have hm := congrArg (2 ^ 64 * ·) hq
      simp only [Nat.mul_add, ← Nat.mul_assoc] at hm
      rw [← hpow128, ← ht1] at hm
      exact hm.symm
    have hdecomp : (w 0).toNat + 2 ^ 64 * (w 1).toNat + ((w 3).toNat + 2 ^ 64 * (w 4).toNat) =
        ((w 10).toNat + 2 ^ 64 * (w 11).toNat) +
          2 ^ 128 * (((w 1).toNat + (w 4).toNat + ((w 12) >>> 63).toNat) / 2 ^ 64) := by
      omega
    have hlt128 : (w 10).toNat + 2 ^ 64 * (w 11).toNat < 2 ^ 128 := by
      have h1 : 2 ^ 64 * (w 11).toNat + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := by
        have := Nat.mul_le_mul_left (2 ^ 64) (show (w 11).toNat + 1 ≤ 2 ^ 64 by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        exact this
      rw [← hpow128] at h1
      omega
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt128]
  exact ⟨hcanon, htag⟩

/-! ## 7. Structural Well-Formedness, Shapes, Negative Teeth & Artifact Emitter -/

/-- All 5 pinned `WPRG` v1 artifacts for `panzk-zktls`. -/
def allChaChaPolyArtifacts : List (String × WordProg) :=
  [ ("chacha20_otk.wprog", chacha20OtkProg),
    ("chacha20_enc_block.wprog", chacha20EncBlockProg),
    ("poly1305_step0.wprog", poly1305Step0Prog),
    ("poly1305_step.wprog", poly1305StepProg),
    ("poly1305_finalize.wprog", poly1305FinalizeProg) ]

private theorem chacha20OtkProgOf_shape (n : Nat) :
    (chacha20OtkProgOf n).wordCount = 6 + 16 * n + 4 ∧ (chacha20OtkProgOf n).rows.length = 16 * n + 4 := by
  obtain ⟨hw, hl⟩ := emitChaCha20Rounds_meta n chachaInitLin 6
  unfold chacha20OtkProgOf
  constructor
  · exact congrArg (· + 4) hw
  · simp only [List.length_append, List.length_cons, List.length_nil, hl]

private theorem chacha20EncBlockProgOf_shape (n : Nat) :
    (chacha20EncBlockProgOf n).wordCount = 6 + 16 * n + 16 ∧ (chacha20EncBlockProgOf n).rows.length = 16 * n + 8 := by
  obtain ⟨hw, hl⟩ := emitChaCha20Rounds_meta n chachaInitLin 6
  unfold chacha20EncBlockProgOf
  constructor
  · exact congrArg (· + 16) hw
  · simp only [List.length_append, List.length_map, List.length_finRange, hl]

theorem chacha20Otk_shape : chacha20OtkProg.wordCount = 170 ∧ chacha20OtkProg.rows.length = 164 :=
  chacha20OtkProgOf_shape 10

theorem chacha20EncBlock_shape : chacha20EncBlockProg.wordCount = 182 ∧ chacha20EncBlockProg.rows.length = 168 :=
  chacha20EncBlockProgOf_shape 10

private theorem chacha20OtkProgOf_wf (n : Nat) : (chacha20OtkProgOf n).WF := by
  obtain ⟨hw, _⟩ := emitChaCha20Rounds_meta n chachaInitLin 6
  obtain ⟨hst, hrows⟩ := emitChaCha20Rounds_bounded n chachaInitLin 6 chachaInitLin_bounded
  intro r hr
  unfold chacha20OtkProgOf at hr ⊢
  dsimp only at hr ⊢
  rw [hw] at hr ⊢
  rcases List.mem_append.mp hr with hr1 | hr2
  · exact WordAndRow.bounded_mono (by omega) (hrows r hr1)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr2
    rcases hr2 with rfl | rfl | rfl | rfl
    · exact add32SingleEntryLin_bounded (WordLin.bounded_mono (by omega) (hst 0))
        (WordLin.bounded_mono (by omega) (chachaInitLin_bounded 0)) (WordLin.bounded_word (by omega))
    · exact add32SingleEntryLin_bounded (WordLin.bounded_mono (by omega) (hst 1))
        (WordLin.bounded_mono (by omega) (chachaInitLin_bounded 1)) (WordLin.bounded_word (by omega))
    · exact add32SingleEntryLin_bounded (WordLin.bounded_mono (by omega) (hst 2))
        (WordLin.bounded_mono (by omega) (chachaInitLin_bounded 2)) (WordLin.bounded_word (by omega))
    · exact add32SingleEntryLin_bounded (WordLin.bounded_mono (by omega) (hst 3))
        (WordLin.bounded_mono (by omega) (chachaInitLin_bounded 3)) (WordLin.bounded_word (by omega))

private theorem chacha20EncBlockProgOf_wf (n : Nat) : (chacha20EncBlockProgOf n).WF := by
  obtain ⟨hw, _⟩ := emitChaCha20Rounds_meta n chachaInitLin 6
  obtain ⟨hst, hrows⟩ := emitChaCha20Rounds_bounded n chachaInitLin 6 chachaInitLin_bounded
  intro r hr
  unfold chacha20EncBlockProgOf at hr ⊢
  dsimp only at hr ⊢
  rw [hw] at hr ⊢
  rcases List.mem_append.mp hr with hr1 | hr2
  · exact WordAndRow.bounded_mono (by omega) (hrows r hr1)
  · rcases List.mem_map.mp hr2 with ⟨i, _, rfl⟩
    exact add32SingleEntryLin_bounded
      (WordLin.bounded_mono (by omega) (hst i))
      (WordLin.bounded_mono (by omega) (chachaInitLin_bounded i))
      (WordLin.bounded_xorC (WordLin.bounded_word (by omega)) (WordLin.bounded_word (by omega)))

theorem chacha20Otk_wf : chacha20OtkProg.WF := chacha20OtkProgOf_wf 10
theorem chacha20EncBlock_wf : chacha20EncBlockProg.WF := chacha20EncBlockProgOf_wf 10

def WordProg.wfB (p : WordProg) : Bool :=
  p.rows.all fun r =>
    r.a.terms.all (fun t => t.1 < p.wordCount) &&
    r.b.terms.all (fun t => t.1 < p.wordCount) &&
    r.c.terms.all (fun t => t.1 < p.wordCount)

theorem poly1305Step0_wf : poly1305Step0Prog.wfB = true := by decide
theorem poly1305Step_wf : poly1305StepProg.wfB = true := by decide
theorem poly1305Finalize_wf : poly1305FinalizeProg.wfB = true := by decide

theorem poly1305Step0_shape : poly1305Step0Prog.wordCount = 15 ∧ poly1305Step0Prog.rows.length = 14 := by decide
theorem poly1305Step_shape : poly1305StepProg.wordCount = 29 ∧ poly1305StepProg.rows.length = 25 := by decide
theorem poly1305Finalize_shape : poly1305FinalizeProg.wordCount = 13 ∧ poly1305FinalizeProg.rows.length = 10 := by decide

/-- Negative tooth: `poly1305FinalizeProg` rejects non-canonical `af = 2^130 - 5`. -/
theorem tooth_finalize_rejects_p (w : Nat → BitVec 64)
    (h0 : w 0 = BitVec.ofNat 64 (2 ^ 64 - 5))
    (h1 : w 1 = BitVec.allOnes 64)
    (h2 : w 2 = 3#64) :
    ¬ poly1305FinalizeProg.Sat w := by
  intro hsat
  have ⟨hcanon, _⟩ := poly1305Finalize_sound w hsat
  unfold val3 poly1305P at hcanon
  rw [h0, h1, h2] at hcanon
  exact absurd hcanon (by decide)

/-- Negative tooth: `poly1305StepProg` rejects non-boolean `sc = 2`. -/
theorem tooth_step_rejects_sc2 (w : Nat → BitVec 64) (h5 : w 5 = 2#64) :
    ¬ poly1305StepProg.Sat w := by
  intro hsat
  have ⟨⟨hsc, _⟩, _⟩ := poly1305_mod1305_step_sound w hsat
  rw [h5] at hsc
  rcases hsc with h | h <;> exact absurd h (by decide)

/-- Negative tooth: `add32_entry_sound` rejects an off-by-one low 32-bit sum. -/
theorem tooth_add32_rejects_bad_sum :
    ¬ ((sll32One (1#64 ^^^ 3#64) &&& sll32One (1#64 ^^^ 3#64)) ^^^
       (sll32One (1#64 ^^^ 1#64 ^^^ 3#64) ^^^ (1#64 ^^^ 1#64 ^^^ 3#64)) = 0#64) := by
  intro h
  have hs := add32_entry_sound h
  exact absurd hs (by decide)

/-- Write all 5 `ChaCha20-Poly1305` CSR `WPRG` v1 binaries into `outDir`. -/
def writeChaChaPolyArtifacts (outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll outDir
  for (fname, prog) in allChaChaPolyArtifacts do
    let bytes := encodeCsrWprg prog
    let path := outDir / fname
    IO.FS.writeBinFile path bytes
    IO.println s!"WPRG {path} (words={prog.wordCount}, rows={prog.rows.length}, bytes={bytes.size})"

end PanZk.ZkTls.ChaChaPolyEmit

/--
info: 'PanZk.ZkTls.ChaChaPolyEmit.add32_entry_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.ZkTls.ChaChaPolyEmit.add32_entry_sound

/--
info: 'PanZk.ZkTls.ChaChaPolyEmit.chacha20Otk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.ZkTls.ChaChaPolyEmit.chacha20Otk_sound

/--
info: 'PanZk.ZkTls.ChaChaPolyEmit.chacha20EncBlock_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.ZkTls.ChaChaPolyEmit.chacha20EncBlock_sound

/--
info: 'PanZk.ZkTls.ChaChaPolyEmit.poly1305_mod1305_step_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.ZkTls.ChaChaPolyEmit.poly1305_mod1305_step_sound

/--
info: 'PanZk.ZkTls.ChaChaPolyEmit.poly1305Finalize_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.ZkTls.ChaChaPolyEmit.poly1305Finalize_sound
