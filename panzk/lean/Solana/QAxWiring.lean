-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.QAxCert
import Dsig.Emit.WotsMerkleWiringDerive
import Dsig.Emit.SpongeBlocks

/-!
# A call list's wiring equations, and the calls they make hold

`dsig_agg::wiring` proves that a committed table of permutation inputs and outputs is wired as a
list of sponge calls (`Call`): it draws a point, and a sumcheck shows that the table satisfies one
linear equation over `GF(2)` per constrained input bit and per expected output bit. `blockInfo dom
cs i b` is the equations of block `b` of call `i`, read off the call's segments directly (no
intermediate public columns): an input byte of the block is a public byte of the message or its
padding (`dom`, zeros, `0x80`) or the zero capacity, a byte of an earlier call's digest, or free;
every non-first block also xors in the previous permutation's output (`chain`); the last block of a
call with `expect` has its first output bytes fixed. The equations are `WiringPermInfo`s, so the
sumcheck that proves `PermInfoHolds` for them is the one the descriptor-derived equations use.

`callsHold_of_table` is the correspondence with `segsMsg`: if every committed output row is `F` of
its input row (`KeccakRows`, the Keccak-GKR obligation) and the table satisfies `blockInfo` for
every block of every call (`CallsEqsHold`, the wiring sumcheck's obligation), then the calls hold
under the sponge over `F` (`CallsHold`): each call's digest is the sponge of its message, its free
bytes have their lengths, its fixed digest is a prefix of its output. It needs of the calls only
that digest copies and fixed digests are whole lanes (`CallWired`), which every layout of
`qaxCalls` meets when `n` is a multiple of 8 (`certCalls_wired`).

`certCircuitSound_of_table` discharges `CertCircuitSound` from `CertTableSound`, the receipt's
obligations stated over the table; `proved_safe_of_table` is `proved_safe` from them.
-/

namespace Solana.QAx

open Dsig.Emit (KeccakState WiringPermInfo PermInfoHolds copyTerm copyTerm_none copyTerm_unique
  byteOfBits testBit_byteOfBits stateBit stateByte xorRate padBlockByte blockStates blockSponge
  blockStates_succ stateBit_empty stateBit_xorRate state_ext stateByte_testBit spongeWith_32
  keccakF1600 keccakP12)
open Dsig.Emit.Duplex (spongeWith)
open Solana.Consensus (Scheme Regime signed HonestSigners Votes)
open Votor (Voter Schedule weight select ranks)

set_option autoImplicit false

/-! ## The equations of a call list -/

/-- Bytes a segment contributes to its call's message. -/
def Seg.len : Seg → Nat
  | .const b => b.length
  | .digest _ n => n
  | .free n => n

def segsLen (segs : List Seg) : Nat := (segs.map Seg.len).sum

/-- A call's message length. -/
def Call.len (c : Call) : Nat := segsLen c.data

/-- The call read past the end of a list. -/
def noCall : Call := ⟨[], none⟩

/-- What a byte of a padded message is: public, byte `t` of call `call`'s digest, or free. -/
inductive Src where
  | const (v : UInt8)
  | copy (call t : Nat)
  | free
  deriving DecidableEq

/-- Byte `m` of the message the segments `segs` make. -/
def segsSrc : List Seg → Nat → Src
  | [], _ => .free
  | s :: ss, m =>
    if m < s.len then
      match s with
      | .const b => .const (b.getD m 0)
      | .digest c _ => .copy c m
      | .free _ => .free
    else segsSrc ss (m - s.len)

/-- Byte `m` of the padding of a `len`-byte message: `dom` at `len`, `0x80` xored into the last
byte of its block. -/
def padByte (dom : UInt8) (len m : Nat) : UInt8 :=
  (if m == len then dom else 0) ^^^ (if m % 136 == 135 then 0x80 else 0)

/-- Byte `m` of call `c`'s padded message. -/
def callSrc (dom : UInt8) (c : Call) (m : Nat) : Src :=
  if m < c.len then segsSrc c.data m else .const (padByte dom c.len m)

/-- Byte `x` of the state block `b` of call `c` absorbs: the padded message in the rate, zero in
the capacity. -/
def stateSrc (dom : UInt8) (c : Call) (b x : Nat) : Src :=
  if x < 136 then callSrc dom c (136 * b + x) else .const 0

def Src.anchored : Src → Bool
  | .free => false
  | _ => true

def Src.constByte : Src → Nat
  | .const v => v.toNat
  | _ => 0

/-- The first permutation of call `i`, and of each call's last block. -/
def callFirst (cs : List Call) (i : Nat) : Nat := ((cs.take i).map fun c => blocks c.len).sum

def callsPerms (cs : List Call) : Nat := (cs.map fun c => blocks c.len).sum

def callLast (cs : List Call) (j : Nat) : Nat := callFirst cs j + blocks (cs.getD j noCall).len - 1

/-- Lane `l` of block `b` copies a digest lane when its first byte is a digest byte. -/
def laneCopyOf (dom : UInt8) (cs : List Call) (c : Call) (b l : Nat) : Option (Nat × Nat × Nat) :=
  match stateSrc dom c b (8 * l) with
  | .copy j t => some (l, callLast cs j, t / 8)
  | _ => none

/-- **The equations of block `b` of call `i`** (`dsig_agg::wiring::calls`): the input bytes that
are not free are anchored, to their public value, xor the previous output when `b > 0`, xor the
digest lane they copy; the last block of a call with `expect` has its first `expect.length` output
bytes fixed. -/
def blockInfo (dom : UInt8) (cs : List Call) (i b : Nat) : WiringPermInfo :=
  let c := cs.getD i noCall
  { perm := callFirst cs i + b
    chain := decide (0 < b)
    masks := fun l => byteOfBits fun k => (stateSrc dom c b (8 * l + k)).anchored
    consts := fun x => (stateSrc dom c b x).constByte
    copies := (List.range 17).filterMap (laneCopyOf dom cs c b)
    expect := if b + 1 = blocks c.len then c.expect.map (fun e x => (e.getD x 0).toNat) else none
    expectLanes := (c.expect.map List.length).getD 0 / 8 }

/-- Digest copies sit on whole lanes: each at a message offset and of a width that are multiples of
8, at most 32 bytes. -/
def SegsWired : List Seg → Nat → Prop
  | [], _ => True
  | s :: ss, off =>
    (∀ j n, s = .digest j n → off % 8 = 0 ∧ n % 8 = 0 ∧ n ≤ 32) ∧ SegsWired ss (off + s.len)

/-- A call the equations can express: whole-lane digest copies and a whole-lane fixed digest. -/
def CallWired (c : Call) : Prop :=
  SegsWired c.data 0 ∧ ∀ e, c.expect = some e → e.length % 8 = 0 ∧ e.length ≤ 32

/-- **The Keccak-GKR obligation**: every row `p < perms` of the table is a state `s` and `F s`
(bit `n` of a row is `stateBit` of its state). -/
def KeccakRows (F : KeccakState → KeccakState) (perms : Nat) (tin tout : Nat → Nat → Bool) : Prop :=
  ∀ p, p < perms → ∃ s : KeccakState,
    (∀ n, n < 1600 → tin p n = stateBit s n) ∧ ∀ n, n < 1600 → tout p n = stateBit (F s) n

/-- **The wiring obligation**: the table satisfies the equations of every block of every call. -/
def CallsEqsHold (dom : UInt8) (cs : List Call) (tin tout : Nat → Nat → Bool) : Prop :=
  ∀ i, i < cs.length → ∀ b, b < blocks (cs.getD i noCall).len → PermInfoHolds tin tout (blockInfo dom cs i b)

/-! ## The outputs and free bytes a table gives -/

/-- Byte `x` of a table row. -/
def tByte (t : Nat → Bool) (x : Nat) : UInt8 := (byteOfBits fun j => t (8 * x + j)).toUInt8

/-- Call `j`'s digest: the first 32 bytes of its last permutation's output row. -/
def tableOut (cs : List Call) (tout : Nat → Nat → Bool) (j : Nat) : Bytes :=
  (List.range 32).map (tByte (tout (callLast cs j)))

/-- Byte `m` of call `i`'s message as the table holds it: its block's input byte, xor the
previous output byte past the first block. -/
def tableMsg (cs : List Call) (tin tout : Nat → Nat → Bool) (i m : Nat) : UInt8 :=
  tByte (tin (callFirst cs i + m / 136)) (m % 136) ^^^
    (if 0 < m / 136 then tByte (tout (callFirst cs i + m / 136 - 1)) (m % 136) else 0)

/-- The segments' fills from the message bytes `W`. -/
def segFills : List Seg → (Nat → UInt8) → Nat → Bytes
  | [], _, _ => []
  | s :: _, W, 0 => (List.range s.len).map W
  | s :: ss, W, k + 1 => segFills ss (fun m => W (s.len + m)) k

def tableFree (cs : List Call) (tin tout : Nat → Nat → Bool) (i : Nat) : Nat → Bytes :=
  segFills (cs.getD i noCall).data (tableMsg cs tin tout i)

/-- The value of a message byte from its source. -/
def srcVal (o : Nat → Bytes) (W : Nat → UInt8) (m : Nat) : Src → UInt8
  | .const v => v
  | .copy j t => (o j).getD t 0
  | .free => W m

/-! ## Bytes and bits -/

theorem byteOfBits_lt (f : Nat → Bool) : byteOfBits f < 256 := by
  unfold byteOfBits
  have h : ∀ (b : Bool) (c : Nat), (if b then c else 0) ≤ c := fun b c => by cases b <;> simp
  have := h (f 0) 1; have := h (f 1) 2; have := h (f 2) 4; have := h (f 3) 8
  have := h (f 4) 16; have := h (f 5) 32; have := h (f 6) 64; have := h (f 7) 128
  omega

theorem tByte_testBit (t : Nat → Bool) (x j : Nat) (hj : j < 8) :
    (tByte t x).toNat.testBit j = t (8 * x + j) := by
  have hlt := byteOfBits_lt fun j => t (8 * x + j)
  have : (tByte t x).toNat = byteOfBits fun j => t (8 * x + j) := by
    simp only [tByte, Nat.toUInt8, UInt8.toNat_ofNat']
    omega
  rw [this, testBit_byteOfBits _ _ hj]

theorem uint8_ext_testBit (a b : UInt8) (h : ∀ j, j < 8 → a.toNat.testBit j = b.toNat.testBit j) : a = b := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · exact h j hj
  · have ha : a.toNat < 2 ^ j := Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hb : b.toNat < 2 ^ j := Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

theorem xor_testBit (a b : UInt8) (j : Nat) :
    (a ^^^ b).toNat.testBit j = (a.toNat.testBit j ^^ b.toNat.testBit j) := by
  show (a ^^^ b).toBitVec.getLsbD j = (a.toBitVec.getLsbD j ^^ b.toBitVec.getLsbD j)
  rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor]

/-! ## Segments -/

theorem segsSrc_copy_lt : ∀ (segs : List Seg) (m j t : Nat), segsSrc segs m = .copy j t → m < segsLen segs
  | [], _, _, _, h => by simp [segsSrc] at h
  | s :: ss, m, j, t, h => by
    unfold segsSrc at h
    simp only [segsLen, List.map_cons, List.sum_cons]
    split at h
    · omega
    · have := segsSrc_copy_lt ss _ j t h
      unfold segsLen at this
      omega

/-- A digest byte's lane starts at a digest byte of the same copy, `t % 8` bytes before it. -/
theorem segsSrc_copy_lane : ∀ (segs : List Seg) (off m j t : Nat), SegsWired segs off →
    segsSrc segs m = .copy j t →
    t < 32 ∧ (off + m) % 8 = t % 8 ∧ (off + m) % 8 ≤ m ∧ segsSrc segs (m - (off + m) % 8) = .copy j (t - t % 8)
  | [], _, _, _, _, _, h => by simp [segsSrc] at h
  | s :: ss, off, m, j, t, hw, h => by
    obtain ⟨hs, hw'⟩ := hw
    unfold segsSrc at h
    split at h
    · rename_i hm
      cases s with
      | const b => simp at h
      | free n => simp at h
      | digest c n =>
        simp only [Src.copy.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ho, hn8, hn32⟩ := hs c n rfl
        simp only [Seg.len] at hm
        refine ⟨by omega, by omega, by omega, ?_⟩
        unfold segsSrc
        rw [ite_eq_left (by simp only [Seg.len]; omega)]
        simp only [Src.copy.injEq, true_and]
        omega
    · rename_i hm
      obtain ⟨h1, h2, h3, h4⟩ := segsSrc_copy_lane ss (off + s.len) (m - s.len) j t hw' h
      have e : (off + m) % 8 = (off + s.len + (m - s.len)) % 8 := by congr 1; omega
      refine ⟨h1, by omega, by omega, ?_⟩
      unfold segsSrc
      rw [ite_eq_right (by omega), e, show m - (off + s.len + (m - s.len)) % 8 - s.len =
        m - s.len - (off + s.len + (m - s.len)) % 8 by omega]
      exact h4

/-- A digest lane is copied whole: the eight bytes from a lane-aligned digest byte are its
consecutive digest bytes. -/
theorem segsSrc_copy_run : ∀ (segs : List Seg) (off m j t : Nat), SegsWired segs off → (off + m) % 8 = 0 →
    segsSrc segs m = .copy j t → ∀ k, k < 8 → segsSrc segs (m + k) = .copy j (t + k)
  | [], _, _, _, _, _, _, h => by simp [segsSrc] at h
  | s :: ss, off, m, j, t, hw, ha, h => by
    obtain ⟨hs, hw'⟩ := hw
    intro k hk
    unfold segsSrc at h
    split at h
    · rename_i hm
      cases s with
      | const b => simp at h
      | free n => simp at h
      | digest c n =>
        simp only [Src.copy.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ho, hn8, hn32⟩ := hs c n rfl
        simp only [Seg.len] at hm
        unfold segsSrc
        rw [ite_eq_left (by simp only [Seg.len]; omega)]
    · rename_i hm
      unfold segsSrc
      rw [ite_eq_right (by omega), show m + k - s.len = m - s.len + k by omega]
      exact segsSrc_copy_run ss (off + s.len) (m - s.len) j t hw' (by omega) h k hk

theorem getD_range_map (l : Bytes) : (List.range l.length).map (fun m => l.getD m 0) = l := by
  apply List.ext_getElem
  · simp
  · intro m h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem take_eq_range_map (l : Bytes) (n : Nat) (h : n ≤ l.length) :
    l.take n = (List.range n).map (fun m => l.getD m 0) := by
  apply List.ext_getElem
  · simp; omega
  · intro m h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h1; omega : m < l.length)]

/-- The message the segments make from their fills is, byte by byte, the value of each byte's
source. -/
theorem segsMsg_fills (o : Nat → Bytes) (ho : ∀ j, (o j).length = 32) :
    ∀ (segs : List Seg) (off : Nat) (W : Nat → UInt8), SegsWired segs off →
      segsMsg o segs (segFills segs W) = (List.range (segsLen segs)).map (fun m => srcVal o W m (segsSrc segs m))
  | [], _, _, _ => by simp [segsMsg, segsLen]
  | s :: ss, off, W, hw => by
    obtain ⟨hs, hw'⟩ := hw
    have ih := segsMsg_fills o ho ss (off + s.len) (fun m => W (s.len + m)) hw'
    simp only [segsMsg]
    have hg : (fun k => segFills (s :: ss) W (k + 1)) = segFills ss (fun m => W (s.len + m)) := rfl
    rw [hg, ih]
    simp only [segsLen, List.map_cons, List.sum_cons]
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    · cases s with
      | const b =>
        show b = (List.range b.length).map (fun m => srcVal o W m (segsSrc (.const b :: ss) m))
        conv => lhs; rw [← getD_range_map b]
        apply List.map_congr_left
        intro m hm
        have hm' : m < b.length := List.mem_range.mp hm
        simp [segsSrc, Seg.len, hm', srcVal]
      | digest c n =>
        obtain ⟨-, -, hn⟩ := hs c n rfl
        show (o c).take n = (List.range n).map (fun m => srcVal o W m (segsSrc (.digest c n :: ss) m))
        rw [take_eq_range_map (o c) n (by rw [ho]; exact hn)]
        apply List.map_congr_left
        intro m hm
        have hm' : m < n := List.mem_range.mp hm
        simp [segsSrc, Seg.len, hm', srcVal]
      | free n =>
        show (List.range n).map W = (List.range n).map (fun m => srcVal o W m (segsSrc (.free n :: ss) m))
        apply List.map_congr_left
        intro m hm
        have hm' : m < n := List.mem_range.mp hm
        simp [segsSrc, Seg.len, hm', srcVal]
    · apply List.map_congr_left
      intro m _
      simp only [Function.comp_apply]
      have hsrc : segsSrc (s :: ss) (s.len + m) = segsSrc ss m := by
        cases s <;> simp [segsSrc, Seg.len] <;> intro h <;> omega
      rw [hsrc]
      cases segsSrc ss m <;> rfl

theorem freeLengths_fills : ∀ (segs : List Seg) (W : Nat → UInt8), FreeLengths segs (segFills segs W)
  | [], _ => trivial
  | s :: ss, W => by
    have ih := freeLengths_fills ss (fun m => W (s.len + m))
    cases s with
    | const b => exact ih
    | digest c n => exact ih
    | free n => exact ⟨by simp [segFills, Seg.len], ih⟩

/-! ## Calls -/

theorem callSrc_copy_lane (dom : UInt8) (c : Call) (hw : CallWired c) (m j t : Nat)
    (h : callSrc dom c m = .copy j t) :
    t < 32 ∧ m % 8 = t % 8 ∧ callSrc dom c (m - m % 8) = .copy j (t - t % 8) := by
  unfold callSrc at h
  split at h
  · rename_i hm
    obtain ⟨h1, h2, h3, h4⟩ := segsSrc_copy_lane c.data 0 m j t hw.1 h
    simp only [Nat.zero_add] at h2 h3 h4
    refine ⟨h1, h2, ?_⟩
    unfold callSrc
    rw [ite_eq_left (by unfold Call.len; exact segsSrc_copy_lt _ _ _ _ h4)]
    exact h4
  · simp at h

theorem callSrc_copy_run (dom : UInt8) (c : Call) (hw : CallWired c) (m j t : Nat) (ha : m % 8 = 0)
    (h : callSrc dom c m = .copy j t) (k : Nat) (hk : k < 8) : callSrc dom c (m + k) = .copy j (t + k) := by
  unfold callSrc at h
  split at h
  · have h' := segsSrc_copy_run c.data 0 m j t hw.1 (by omega) h k hk
    unfold callSrc
    rw [ite_eq_left (by unfold Call.len; exact segsSrc_copy_lt _ _ _ _ h')]
    exact h'
  · simp at h

theorem take_succ_sum (cs : List Call) (g : Call → Nat) (i : Nat) (hi : i < cs.length) :
    ((cs.take (i + 1)).map g).sum = ((cs.take i).map g).sum + g (cs.getD i noCall) := by
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem callFirst_add_le (cs : List Call) (i : Nat) (hi : i < cs.length) :
    callFirst cs i + blocks (cs.getD i noCall).len ≤ callsPerms cs := by
  unfold callFirst callsPerms
  rw [← take_succ_sum cs (fun c => blocks c.len) i hi]
  conv => rhs; rw [← List.take_append_drop (i + 1) cs]
  rw [List.map_append, List.sum_append]
  omega

theorem blocks_pos (len : Nat) : 0 < blocks len := Nat.succ_pos _

/-! ## A block's equations give the sponge's block -/

section Table

variable (F : KeccakState → KeccakState) (dom : UInt8) (cs : List Call) (tin tout : Nat → Nat → Bool)

/-- Call `i`'s message as the table holds it. -/
def tableMsgBytes (i : Nat) : Bytes :=
  (List.range (cs.getD i noCall).len).map fun m =>
    srcVal (tableOut cs tout) (tableMsg cs tin tout i) m (segsSrc (cs.getD i noCall).data m)

theorem tableOut_length (j : Nat) : (tableOut cs tout j).length = 32 := by simp [tableOut]

/-- The block byte the sponge xors in is the value of the byte's source. -/
theorem padBlockByte_tableMsg (i b x : Nat) (hx : x < 136) :
    padBlockByte (tableMsgBytes cs tin tout i) dom b x =
      srcVal (tableOut cs tout) (tableMsg cs tin tout i) (136 * b + x) (callSrc dom (cs.getD i noCall) (136 * b + x)) := by
  unfold padBlockByte callSrc tableMsgBytes
  simp only [List.length_map, List.length_range]
  split
  · rename_i hm
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
    rfl
  · simp only [srcVal, padByte]
    congr 2
    rw [show (136 * b + x) % 136 = x by omega]

theorem laneCopyOf_lane (c : Call) (b l : Nat) (e : Nat × Nat × Nat) (h : laneCopyOf dom cs c b l = some e) :
    e.1 = l := by
  unfold laneCopyOf at h
  split at h
  · cases h; rfl
  · cases h

theorem copies_pairwise (c : Call) (b : Nat) :
    ((List.range 17).filterMap (laneCopyOf dom cs c b)).Pairwise (fun a b => a.1 ≠ b.1) := by
  rw [List.pairwise_filterMap]
  refine (List.nodup_range).imp ?_
  intro a a' hab e he e' he'
  rw [laneCopyOf_lane dom cs c b a e he, laneCopyOf_lane dom cs c b a' e' he']
  exact hab

/-- A byte that is not a digest byte has no lane copy. -/
theorem copies_none (c : Call) (hw : CallWired c) (b x : Nat) (hx : ∀ j t, stateSrc dom c b x ≠ .copy j t) :
    ∀ e ∈ (List.range 17).filterMap (laneCopyOf dom cs c b), e.1 ≠ x / 8 := by
  intro e he hl
  obtain ⟨l, hl17, hlc⟩ := List.mem_filterMap.mp he
  have hl' := laneCopyOf_lane dom cs c b l e hlc
  have hl17' := List.mem_range.mp hl17
  unfold laneCopyOf at hlc
  split at hlc
  · rename_i j t hs
    unfold stateSrc at hs
    rw [ite_eq_left (by omega)] at hs
    have hrun := callSrc_copy_run dom c hw (136 * b + 8 * l) j t (by omega) hs (x % 8) (by omega)
    apply hx j (t + x % 8)
    unfold stateSrc
    rw [ite_eq_left (by omega), show 136 * b + x = 136 * b + 8 * l + x % 8 by omega]
    exact hrun
  · cases hlc

/-- **One block.** If the state before block `b` of call `i` is the previous permutation's output
(zero for `b = 0`) and the table satisfies the block's equations, xoring the sponge's block into
it gives the block's input row. -/
theorem block_input (i b : Nat) (hw : CallWired (cs.getD i noCall)) (st : KeccakState)
    (hPrev : ∀ n, n < 1600 → stateBit st n = (decide (0 < b) && tout (callFirst cs i + b - 1) n))
    (hH : PermInfoHolds tin tout (blockInfo dom cs i b)) :
    ∀ n, n < 1600 → stateBit (xorRate st (padBlockByte (tableMsgBytes cs tin tout i) dom b)) n =
      tin (callFirst cs i + b) n := by
  intro n hn
  have hl : n / 64 < 25 := by omega
  have hz : n % 64 < 64 := Nat.mod_lt _ (by decide)
  have hn' : n = 64 * (n / 64) + n % 64 := by omega
  rw [hn', stateBit_xorRate st _ (n / 64) (n % 64) hl hz, ← hn']
  -- byte `x`, bit `j`
  have hx8 : 8 * (n / 64) + n % 64 / 8 = n / 8 := by omega
  have hjj : n % 64 % 8 = n % 8 := by omega
  rw [hx8, hjj]
  have hnx : n = 8 * (n / 8) + n % 8 := by omega
  have hj8 : n % 8 < 8 := Nat.mod_lt _ (by decide)
  let c := cs.getD i noCall
  let P := callFirst cs i
  -- the block's equation at this bit, when the byte is anchored
  have heq : (stateSrc dom c b (n / 8)).anchored = true →
      tin (P + b) n = (((stateSrc dom c b (n / 8)).constByte.testBit (n % 8) !=
        (decide (0 < b) && tout (P + b - 1) n)) !=
          copyTerm tout ((List.range 17).filterMap (laneCopyOf dom cs c b)) (n / 8) (n % 8)) := by
    intro ha
    have hmask : (byteOfBits fun k => (stateSrc dom c b (8 * (n / 64) + k)).anchored).testBit (n % 64 / 8) = true := by
      rw [testBit_byteOfBits _ _ (by omega), hx8]; exact ha
    have := hH.1 (n / 64) hl (n % 64 / 8) (by omega) hmask (n % 8) hj8
    rw [show 8 * (8 * (n / 64) + n % 64 / 8) + n % 8 = n by omega, hx8] at this
    exact this
  have hprev := hPrev n hn
  cases hs : stateSrc dom c b (n / 8) with
  | const v =>
    have hnc : ∀ j t, stateSrc dom c b (n / 8) ≠ .copy j t := by intro j t h; rw [hs] at h; cases h
    have hct := copyTerm_none tout (n / 8) (n % 8) _ (copies_none dom cs c hw b (n / 8) hnc)
    have e := heq (by rw [hs]; rfl)
    rw [hs, hct] at e
    simp only [Src.constByte, Bool.bne_false] at e
    rw [e]
    by_cases hl17 : n / 64 < 17
    · rw [ite_eq_left hl17, hprev]
      have hblk : padBlockByte (tableMsgBytes cs tin tout i) dom b (n / 8) = v := by
        rw [padBlockByte_tableMsg dom cs tin tout i b (n / 8) (by omega)]
        unfold stateSrc at hs
        rw [ite_eq_left (by omega)] at hs
        rw [hs]; rfl
      rw [hblk]
      cases v.toNat.testBit (n % 8) <;> cases (decide (0 < b) && tout (P + b - 1) n) <;> rfl
    · rw [ite_eq_right hl17, hprev]
      unfold stateSrc at hs
      rw [ite_eq_right (by omega)] at hs
      cases hs
      simp <;> rfl
  | copy j t =>
    have hx : n / 8 < 136 := by
      unfold stateSrc at hs; split at hs
      · assumption
      · cases hs
    have hs' : callSrc dom c (136 * b + n / 8) = .copy j t := by
      unfold stateSrc at hs; rw [ite_eq_left hx] at hs; exact hs
    obtain ⟨ht, hmod, hlane⟩ := callSrc_copy_lane dom c hw _ j t hs'
    have hmem : (n / 8 / 8, callLast cs j, (t - t % 8) / 8) ∈ (List.range 17).filterMap (laneCopyOf dom cs c b) := by
      apply List.mem_filterMap.mpr
      refine ⟨n / 8 / 8, List.mem_range.mpr (by omega), ?_⟩
      unfold laneCopyOf stateSrc
      rw [ite_eq_left (by omega), show 136 * b + 8 * (n / 8 / 8) = 136 * b + n / 8 - (136 * b + n / 8) % 8 by omega, hlane]
    have hct := copyTerm_unique tout (n / 8) (n % 8) (callLast cs j) ((t - t % 8) / 8) _
      (copies_pairwise dom cs c b) hmem
    have e := heq (by rw [hs]; rfl)
    rw [hs, hct] at e
    simp only [Src.constByte, Nat.zero_testBit, Bool.false_bne] at e
    rw [show 8 * (8 * ((t - t % 8) / 8) + n / 8 % 8) + n % 8 = 8 * t + n % 8 by omega] at e
    rw [e, ite_eq_left (by omega), hprev]
    have hblk : padBlockByte (tableMsgBytes cs tin tout i) dom b (n / 8) = tByte (tout (callLast cs j)) t := by
      rw [padBlockByte_tableMsg dom cs tin tout i b (n / 8) hx, hs']
      simp only [srcVal, tableOut]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
      rfl
    rw [hblk, tByte_testBit _ _ _ hj8]
  | free =>
    have hx : n / 8 < 136 := by
      unfold stateSrc at hs; split at hs
      · assumption
      · cases hs
    have hs' : callSrc dom c (136 * b + n / 8) = .free := by
      unfold stateSrc at hs; rw [ite_eq_left hx] at hs; exact hs
    rw [ite_eq_left (by omega), hprev]
    have hblk : padBlockByte (tableMsgBytes cs tin tout i) dom b (n / 8) = tableMsg cs tin tout i (136 * b + n / 8) := by
      rw [padBlockByte_tableMsg dom cs tin tout i b (n / 8) hx, hs']; rfl
    rw [hblk]
    unfold tableMsg
    rw [show (136 * b + n / 8) / 136 = b by omega, show (136 * b + n / 8) % 136 = n / 8 by omega,
      xor_testBit, tByte_testBit _ _ _ hj8, ← hnx]
    by_cases hb : 0 < b
    · rw [ite_eq_left hb, tByte_testBit _ _ _ hj8, ← hnx]
      simp only [hb, decide_true, Bool.true_and]
      cases tin (P + b) n <;> cases tout (P + b - 1) n <;> rfl
    · rw [ite_eq_right hb]
      simp only [hb, decide_false, Bool.false_and]
      show (false ^^ (tin (P + b) n ^^ (0 : UInt8).toNat.testBit (n % 8))) = tin (P + b) n
      simp

/-- The sponge's state after each block of call `i` is the row of that block's permutation. -/
theorem block_states (i : Nat) (hi : i < cs.length) (hw : CallWired (cs.getD i noCall))
    (hrows : KeccakRows F (callsPerms cs) tin tout) (hH : CallsEqsHold dom cs tin tout) :
    ∀ b, b ≤ blocks (cs.getD i noCall).len → ∀ n, n < 1600 →
      stateBit (blockStates F (tableMsgBytes cs tin tout i) dom b) n =
        (decide (0 < b) && tout (callFirst cs i + b - 1) n)
  | 0, _, n, _ => by simp [Dsig.Emit.blockStates_zero, stateBit_empty]
  | b + 1, hb, n, hn => by
    have hprev := block_states i hi hw hrows hH b (by omega)
    have hin := block_input dom cs tin tout i b hw _ hprev (hH i hi b (by omega))
    obtain ⟨s, hs, hsF⟩ := hrows (callFirst cs i + b)
      (Nat.lt_of_lt_of_le (by omega) (callFirst_add_le cs i hi))
    have hst : xorRate (blockStates F (tableMsgBytes cs tin tout i) dom b)
        (padBlockByte (tableMsgBytes cs tin tout i) dom b) = s :=
      state_ext _ _ fun m hm => (hin m hm).trans (hs m hm)
    rw [blockStates_succ, hst, ← hsF n hn]
    simp

/-- **Call `i` holds.** Its digest (the table's last output row) is the sponge of its message
(the table's message), its free bytes have their lengths, its fixed digest is a prefix. -/
theorem call_holds (i : Nat) (hi : i < cs.length) (hw : CallWired (cs.getD i noCall))
    (hrows : KeccakRows F (callsPerms cs) tin tout) (hH : CallsEqsHold dom cs tin tout) :
    Holds (fun m => spongeWith F m dom 32) (tableOut cs tout) (tableFree cs tin tout) (cs.getD i noCall) i := by
  have hmsg : segsMsg (tableOut cs tout) (cs.getD i noCall).data (tableFree cs tin tout i) =
      tableMsgBytes cs tin tout i :=
    segsMsg_fills _ (tableOut_length cs tout) _ 0 _ hw.1
  have hlen : (tableMsgBytes cs tin tout i).length = (cs.getD i noCall).len := by simp [tableMsgBytes]
  have hnb : (tableMsgBytes cs tin tout i).length / 136 + 1 = blocks (cs.getD i noCall).len := by
    rw [hlen]; rfl
  have hlast := block_states F dom cs tin tout i hi hw hrows hH _ (Nat.le_refl _)
  have hpos := blocks_pos (cs.getD i noCall).len
  have hL : callLast cs i = callFirst cs i + blocks (cs.getD i noCall).len - 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · show tableOut cs tout i = spongeWith F (segsMsg (tableOut cs tout) (cs.getD i noCall).data (tableFree cs tin tout i)) dom 32
    rw [hmsg, spongeWith_32, blockSponge, hnb]
    unfold tableOut
    apply List.map_congr_left
    intro x hx
    have hx32 := List.mem_range.mp hx
    apply uint8_ext_testBit
    intro j hj
    rw [tByte_testBit _ _ _ hj, stateByte_testBit _ _ _ hj, hlast _ (by omega), hL]
    simp only [hpos, decide_true, Bool.true_and]
  · exact freeLengths_fills _ _
  · intro e he
    have hw2 := hw.2 e he
    have hB := (hH i hi (blocks (cs.getD i noCall).len - 1) (by omega)).2
    have hexp : (blockInfo dom cs i (blocks (cs.getD i noCall).len - 1)).expect =
        some (fun x => (e.getD x 0).toNat) := by
      simp only [blockInfo, show blocks (cs.getD i noCall).len - 1 + 1 = blocks (cs.getD i noCall).len by omega,
        ite_true, he, Option.map_some]
    have hlanes : (blockInfo dom cs i (blocks (cs.getD i noCall).len - 1)).expectLanes = e.length / 8 := by
      simp only [blockInfo, he, Option.map_some, Option.getD_some]
    have hperm : (blockInfo dom cs i (blocks (cs.getD i noCall).len - 1)).perm = callLast cs i := by
      simp only [blockInfo, hL]; omega
    have hbit := hB _ hexp
    rw [hlanes, hperm] at hbit
    apply List.ext_getElem
    · simp [tableOut]; omega
    · intro x h1 h2
      simp only [tableOut, List.getElem_take, List.getElem_map, List.getElem_range]
      apply uint8_ext_testBit
      intro j hj
      rw [tByte_testBit _ _ _ hj, hbit x (by omega) j hj]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

end Table

theorem holdsFrom_iff (H : Bytes → Bytes) (o : Nat → Bytes) (f : Nat → Nat → Bytes) :
    ∀ (cs : List Call) (base : Nat), HoldsFrom H o f cs base ↔ ∀ i (h : i < cs.length), Holds H o f cs[i] (base + i)
  | [], _ => by simp [HoldsFrom]
  | c :: cs, base => by
    simp only [HoldsFrom, holdsFrom_iff H o f cs (base + 1), List.length_cons]
    constructor
    · rintro ⟨h0, hr⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i =>
        have := hr i (by omega)
        simpa [show base + 1 + i = base + (i + 1) by omega] using this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      simpa [show base + (i + 1) = base + 1 + i by omega] using this

/-- The calls hold with the outputs and free bytes the table's rows carry (`tableOut`, `tableFree`). -/
theorem holdsFrom_of_table (F : KeccakState → KeccakState) (dom : UInt8) (cs : List Call)
    (hw : ∀ c ∈ cs, CallWired c) (tin tout : Nat → Nat → Bool)
    (hrows : KeccakRows F (callsPerms cs) tin tout) (hH : CallsEqsHold dom cs tin tout) :
    HoldsFrom (fun m => spongeWith F m dom 32) (tableOut cs tout) (tableFree cs tin tout) cs 0 := by
  refine (holdsFrom_iff _ _ _ cs 0).mpr fun i hi => ?_
  have hget : cs.getD i noCall = cs[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have := call_holds F dom cs tin tout i hi (hget ▸ hw _ (List.getElem_mem hi)) hrows hH
  rw [hget] at this
  simpa using this

/-- **The wiring and the Keccak rows make the calls hold.** If every committed output row is `F`
of its input row and the table satisfies the equations of every block of every call (and the calls
copy and fix whole lanes), the calls hold under the sponge over `F` with domain byte `dom`. -/
theorem callsHold_of_table (F : KeccakState → KeccakState) (dom : UInt8) (cs : List Call)
    (hw : ∀ c ∈ cs, CallWired c) (tin tout : Nat → Nat → Bool)
    (hrows : KeccakRows F (callsPerms cs) tin tout) (hH : CallsEqsHold dom cs tin tout) :
    CallsHold (fun m => spongeWith F m dom 32) cs :=
  ⟨_, _, holdsFrom_of_table F dom cs hw tin tout hrows hH⟩

/-! ## The scheme's sponges -/

/-- The permutation and domain byte of the scheme's sponge. -/
def Hash.perm : Hash → KeccakState → KeccakState
  | .keccak256 => keccakF1600
  | .turboShake256 => keccakP12

def Hash.dom : Hash → UInt8
  | .keccak256 => 0x01
  | .turboShake256 => 0x51

theorem Hash.eval_eq_sponge (h : Hash) : h.eval = fun b => spongeWith h.perm b h.dom 32 := by
  funext b
  cases h
  · rfl
  · show Dsig.Emit.turboShake256List b 0x51 32 = spongeWith keccakP12 b 0x51 32
    rw [Dsig.Emit.Duplex.spongeWith_keccakP12]

/-! ## The qAx layout is wired when `n` is a multiple of 8 -/

/-- Parameters whose values are whole lanes: `n` a multiple of 8, at most 32. -/
def Params.Wired (p : Params) : Prop := p.n % 8 = 0 ∧ p.n ≤ 32

/-- The presets' values are whole lanes. -/
theorem presets_wired (h : Hash) : (ax192 h).Wired ∧ (q160 h).Wired ∧ (q128 h).Wired ∧ tiny.Wired := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [ax192, q160, q128, tiny]

theorem segsWired_const_cons (b : Bytes) (ss : List Seg) (off : Nat) (h : SegsWired ss (off + b.length)) :
    SegsWired (.const b :: ss) off :=
  ⟨fun _ _ h' => (by cases h'), h⟩

theorem segsWired_free_cons (n : Nat) (ss : List Seg) (off : Nat) (h : SegsWired ss (off + n)) :
    SegsWired (.free n :: ss) off :=
  ⟨fun _ _ h' => (by cases h'), h⟩

/-- Segments that are all `n`-byte values, free or copied, from a lane-aligned offset. -/
theorem segsWired_values (n : Nat) (hn8 : n % 8 = 0) (hn : n ≤ 32) :
    ∀ (segs : List Seg) (off : Nat), off % 8 = 0 → (∀ s ∈ segs, s = .free n ∨ ∃ j, s = .digest j n) →
      SegsWired segs off
  | [], _, _, _ => trivial
  | s :: ss, off, ho, h => by
    have hlen : s.len = n := by
      rcases h s List.mem_cons_self with rfl | ⟨j, rfl⟩ <;> rfl
    refine ⟨fun j m hs => ?_, ?_⟩
    · subst hs
      rcases h _ List.mem_cons_self with h' | ⟨j', h'⟩
      · cases h'
      · cases h'; exact ⟨ho, hn8, hn⟩
    · exact segsWired_values n hn8 hn ss (off + s.len) (by rw [hlen]; omega)
        (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))

theorem chainCalls_wired (p : Params) (hp : p.Wired) (seed : Bytes) (hseed : seed.length = p.n) (leaf j : Nat) :
    ∀ k idx pos (x : Seg), (x = .free p.n ∨ ∃ i, x = .digest i p.n) →
      ∀ c ∈ chainCalls p seed leaf j idx pos k x, CallWired c
  | 0, _, _, _, _ => by simp [chainCalls]
  | k + 1, idx, pos, x, hx => by
    intro c hc
    simp only [chainCalls, List.mem_cons] at hc
    rcases hc with rfl | hc
    · refine ⟨segsWired_const_cons _ _ _ (segsWired_values p.n hp.1 hp.2 [x] _ ?_ ?_), by simp⟩
      · have := hp.1
        simp only [Nat.zero_add, List.length_append, adrs_length, hseed]; omega
      · simpa using hx
    · exact chainCalls_wired p hp seed hseed leaf j k (idx + 1) (pos + 1) _ (Or.inr ⟨idx, rfl⟩) c hc

theorem chainsFrom_wired (p : Params) (hp : p.Wired) (seed : Bytes) (hseed : seed.length = p.n) (leaf : Nat) :
    ∀ (ds : List Nat) (j start : Nat),
      (∀ c ∈ (chainsFrom p seed leaf j start ds).1, CallWired c) ∧
        ∀ s ∈ (chainsFrom p seed leaf j start ds).2, s = .free p.n ∨ ∃ i, s = .digest i p.n
  | [], _, _ => by simp [chainsFrom]
  | x :: xs, j, start => by
    have ih := chainsFrom_wired p hp seed hseed leaf xs (j + 1) (start + (p.w - 1 - x))
    simp only [chainsFrom, List.mem_append, List.mem_cons]
    refine ⟨fun c hc => ?_, fun s hs => ?_⟩
    · rcases hc with hc | hc
      · exact chainCalls_wired p hp seed hseed leaf j _ start x _ (Or.inl rfl) c hc
      · exact ih.1 c hc
    · rcases hs with rfl | hs
      · unfold chainEnd
        split
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rfl⟩
      · exact ih.2 s hs

theorem pathCalls_wired (p : Params) (hp : p.Wired) (seed root : Bytes) (hseed : seed.length = p.n)
    (hroot : root.length = p.n) :
    ∀ lvl idx cur k, ∀ c ∈ pathCalls p seed root lvl idx cur k, CallWired c
  | _, _, _, 0 => by simp [pathCalls]
  | lvl, idx, cur, k + 1 => by
    intro c hc
    simp only [pathCalls, List.mem_cons] at hc
    rcases hc with rfl | hc
    · refine ⟨segsWired_const_cons _ _ _ (segsWired_values p.n hp.1 hp.2 _ _ ?_ ?_), ?_⟩
      · have := hp.1
        simp only [Nat.zero_add, List.length_append, adrs_length, hseed]; omega
      · intro s hs
        split at hs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs <;>
          rcases hs with rfl | rfl <;> simp
      · intro e he
        by_cases hk : k = 0
        · simp only [hk, ite_true, Option.some.injEq] at he
          subst he; rw [hroot]; exact hp
        · simp [hk] at he
    · exact pathCalls_wired p hp seed root hseed hroot (lvl + 1) (idx / 2) (cur + 1) k c hc

theorem topExpect_wired (p : Params) (hp : p.Wired) (key : Bytes) (hkey : key.length = 2 * p.n) :
    ∀ e, topExpect p key = some e → e.length % 8 = 0 ∧ e.length ≤ 32 := by
  intro e he
  unfold topExpect at he
  split at he
  · have := hp.1; have := hp.2
    cases he; simp only [List.length_drop, hkey]; constructor <;> omega
  · cases he

theorem qaxCalls_wired (p : Params) (hp : p.Wired) (ks : Kinds) (msg key : Bytes) (hint : Option Bytes)
    (base : Nat) (cs : List Call) (h : qaxCalls p ks msg key hint base = some cs) : ∀ c ∈ cs, CallWired c := by
  unfold qaxCalls at h
  split at h
  · rename_i hg
    have hkey := hg.1
    have hseed : (key.take p.n).length = p.n := by simp [hkey]; omega
    have hroot : (key.drop p.n).length = p.n := by simp [hkey]; omega
    have hpath := pathCalls_wired p hp (key.take p.n) (key.drop p.n) hseed hroot
    have htop := topExpect_wired p hp key hkey
    split at h
    · split at h
      · cases h
        intro c hc
        simp only [zeroCalls, List.mem_cons] at hc
        rcases hc with rfl | hc
        · refine ⟨segsWired_const_cons _ _ _ (segsWired_free_cons _ _ _ trivial), htop⟩
        · exact hpath _ _ _ _ c hc
      · cases h
    · split at h
      · rename_i d _ hd
        cases h
        have hch := chainsFrom_wired p hp (key.take p.n) hseed (voteLeaf p msg) (digits p d) 0 (base + 1)
        intro c hc
        simp only [fullCalls, fullChains, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with ((rfl | hc) | rfl) | hc
        · refine ⟨segsWired_const_cons _ _ _ (segsWired_free_cons _ _ _
            (segsWired_const_cons _ _ _ trivial)), ?_⟩
          intro e he; cases he; rw [hd.1]; decide
        · exact hch.1 c hc
        · refine ⟨segsWired_const_cons _ _ _ (segsWired_values p.n hp.1 hp.2 _ _ ?_ hch.2), htop⟩
          have := hp.1
          simp only [Nat.zero_add, List.length_append, adrs_length, hseed]; omega
        · exact hpath _ _ _ _ c hc
      · cases h
    · cases h
  · cases h

theorem certCalls_wired (p : Params) (hp : p.Wired) (ks : Kinds) (msg : Bytes) :
    ∀ (keys : List Bytes) (hints : List (Option Bytes)) (base : Nat) (cs : List Call),
      certCalls p ks msg keys hints base = some cs → ∀ c ∈ cs, CallWired c
  | [], [], _, cs, h => by simp only [certCalls, Option.some.injEq] at h; subst h; simp
  | key :: keys, hint :: hints, base, cs, h => by
    simp only [certCalls] at h
    split at h
    · cases h
    · rename_i one hone
      split at h
      · cases h
      · rename_i rest hrest
        cases h
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact qaxCalls_wired p hp ks msg key hint base one hone c hc
        · exact certCalls_wired p hp ks msg keys hints _ rest hrest c hc
  | [], _ :: _, _, _, h => by simp [certCalls] at h
  | _ :: _, [], _, _, h => by simp [certCalls] at h

/-! ## The certificate -/

/-- What an extractor finds in a certificate proof at a statement: the hints and the table's input
and output rows. -/
structure CertTable where
  hints : List (Option Bytes)
  tin : Nat → Nat → Bool
  tout : Nat → Nat → Bool

/-- **What a certificate proof establishes about its table**, of the receipt `r` with the bitmap
`bits` and the table `w slot hash` an extractor finds in it: accepted for `(slot, hash, bits)`, it
gives Votor's threshold over the schedule's stakes and, for the calls laid out for the included
voters' keys with the table's hints, permutation rows that are `F`'s (`KeccakRows`, `F` the scheme's
permutation) and satisfy the equations of every block of every call (`CallsEqsHold`, at the scheme's
domain byte). It is said of a receipt shown, as `CertCircuitSound` is.

Who discharges each part: the threshold is `dsig_agg::qax::CertStatement::check` on the public
roster; `KeccakRows` is the Keccak-GKR over the committed boundary table and its opening;
`CallsEqsHold` is the wiring sumcheck `dsig_agg::wiring::prove_calls` / `verify_calls` over the
equations `blockInfo` of `certCalls`, whose point is drawn after the certificate transcript has
absorbed the statement digest (`hash_leaf` of `CertStatement::encode`: parameters, kinds,
threshold, roster commitment, message, bitmap) and the hints, of which the calls are a function
(`certCalls`). The sumcheck's and the opening's soundness errors are outside this statement. -/
def CertTableSound (p : Params) (ks : Kinds) (key : Voter → Bytes) (kind num den : Nat) (s : Schedule)
    (accepts : Bytes → Nat → Bytes → List Bool → Prop) (r : Bytes) (bits : List Bool)
    (w : Nat → Bytes → CertTable) : Prop :=
  ∀ slot hash, accepts r slot hash bits →
    bits.length ≤ (ranks s).length ∧ 0 < weight (ranks s) ∧
      num * weight (ranks s) ≤ den * weight (select (ranks s) bits) ∧
      ∃ cs, certCalls p ks (message kind slot hash) ((select (ranks s) bits).map key) (w slot hash).hints 0 = some cs ∧
        KeccakRows p.hash.perm (callsPerms cs) (w slot hash).tin (w slot hash).tout ∧
          CallsEqsHold p.hash.dom cs (w slot hash).tin (w slot hash).tout

/-- The witness of the calls that a table carries: its hints, and the outputs and free bytes of its
rows for the calls those hints lay out. -/
def tableWit (p : Params) (ks : Kinds) (key : Voter → Bytes) (kind : Nat) (s : Schedule) (bits : List Bool)
    (w : Nat → Bytes → CertTable) (slot : Nat) (hash : Bytes) : CertWit :=
  let cs := (certCalls p ks (message kind slot hash) ((select (ranks s) bits).map key) (w slot hash).hints 0).getD []
  ⟨(w slot hash).hints, tableOut cs (w slot hash).tout, tableFree cs (w slot hash).tin (w slot hash).tout⟩

/-- **The table obligations discharge `CertCircuitSound`**: the calls of a receipt shown hold
under the scheme's sponge with the table's rows (`holdsFrom_of_table`, the layout wired by
`certCalls_wired`). -/
theorem certCircuitSound_of_table {p : Params} {ks : Kinds} {key : Voter → Bytes} {kind num den : Nat}
    {s : Schedule} {accepts : Bytes → Nat → Bytes → List Bool → Prop} {r : Bytes} {bits : List Bool}
    {w : Nat → Bytes → CertTable} (hp : p.Wired)
    (h : CertTableSound p ks key kind num den s accepts r bits w) :
    CertCircuitSound p ks key kind num den s accepts r bits (tableWit p ks key kind s bits w) := by
  intro slot hash ha
  obtain ⟨hlen, hpos, hq, cs, hcs, hrows, hH⟩ := h slot hash ha
  refine ⟨hlen, hpos, hq, cs, hcs, ?_⟩
  simp only [tableWit, hcs, Option.getD_some]
  rw [Hash.eval_eq_sponge]
  exact holdsFrom_of_table _ _ cs (certCalls_wired p hp ks _ _ _ 0 cs hcs) _ _ hrows hH

/-- **Two qAx certificate proofs are as safe as the votes they stand for**, given the table
obligations of each (`CertTableSound`); the votes are the signatures their tables' calls carry. -/
theorem proved_safe_of_table {p : Params} {ks : Kinds} {key : Voter → Bytes} {kind num den : Nat}
    {s : Schedule} {accepts : Bytes → Nat → Bytes → List Bool → Prop} {e e' : Bytes × List Bool}
    {w w' : Nat → Bytes → CertTable} (hp : p.Wired)
    (table : CertTableSound p ks key kind num den s accepts e.1 e.2 w)
    (table' : CertTableSound p ks key kind num den s accepts e'.1 e'.2 w') (bad : Voter → Bool)
    (faults : den * weight ((ranks s).filter bad) + den * weight (ranks s) < 2 * num * weight (ranks s))
    (honest : ∀ slot x y, HonestSigners (scheme p ks) key (votesAs kind) s bad
      ((witVotes p ks key kind s e.2 (tableWit p ks key kind s e.2 w) slot x).signed ++
        (witVotes p ks key kind s e'.2 (tableWit p ks key kind s e'.2 w') slot y).signed)) :
    (proved accepts).Agree s e e' :=
  proved_safe_of_calls (certCircuitSound_of_table hp table) (certCircuitSound_of_table hp table') bad faults honest

end Solana.QAx
