import Dsig.Compiler.SlabDsl

/-!
# `KECCAK256` (`Keccak-f[1600]`, 24 rounds) as `SlabAndRow`s

The EVM `KECCAK256` opcode is the Keccak sponge with rate 136 bytes, capacity 64 bytes, the
`pad10*1` rule with domain byte `0x01`, and the full 24-round permutation `Keccak-f[1600]`.

* `keccakF`: the 24 rounds on 25 limbs (`keccakRoundBV` with the 24 FIPS 202 round constants);
  `keccakFArray_bridge` identifies it with the FIPS 202 reference `Dsig.Emit.MlDsa.keccakF`.
* `keccak256Words msg`: the 32-byte digest of a byte string of any length, as 4 little-endian
  words (word `i` holds digest bytes `8 i ..< 8 i + 8`). Absorbing is defined block by block
  (`spongeState`) over the padded message `k256Pad msg`.
* `emitKeccakF base`: 600 chi rows over the 25 states at `base ..< base + 625`.
* `spongeRows`: the absorb rows chaining rate blocks through a list of permutation slots;
  `keccak256SlotsW` and `keccak256FlatW` are the `SlabM` gadgets, `keccak256SlotsW_sound` says
  their output is `keccak256Words (pfx ++ LE bytes of the message words)`.
* `bswap64W`, `add128W`, `nonZero128MaskW`: byte reversal (big-endian `uint` fields), 128-bit
  addition without overflow, and the non-zero mask of a 128-bit value.

A 32-byte EVM value `v` (memory bytes `v[0] .. v[31]`) is carried as 4 words, word `i` being
`v[8 i .. 8 i + 8]` read little-endian. Under that convention, `abi.encodePacked` of 32-byte
values is word concatenation, and a `uint128` is the two words `bswap64 hi, bswap64 lo`.
-/

namespace PanZk.Keccak.Keccak256Slab

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open Dsig.Emit.MlDsa (keccakRC)

set_option autoImplicit false

/-! ## 1. `Keccak-f[1600]` -/

/-- Round constant `k` of `Keccak-f[1600]`. -/
def rcF (k : Nat) : BitVec 64 := (keccakRC.getD k 0).toBitVec

/-- The first `n` rounds of `Keccak-f[1600]`. -/
def keccakFRounds (n : Nat) (s : Nat → BitVec 64) : Nat → BitVec 64 :=
  (List.range n).foldl (fun st k => keccakRoundBV (rcF k) st) s

/-- `Keccak-f[1600]` on 25 limbs. -/
def keccakF (s : Nat → BitVec 64) : Nat → BitVec 64 := keccakFRounds 24 s

theorem keccakFRounds_succ (n : Nat) (s : Nat → BitVec 64) :
    keccakFRounds (n + 1) s = keccakRoundBV (rcF n) (keccakFRounds n s) := by
  unfold keccakFRounds
  rw [List.range_succ, List.foldl_append]
  rfl

theorem keccakFRounds_congr {s t : Nat → BitVec 64} (h : ∀ j, j < 25 → s j = t j) :
    ∀ n i, i < 25 → keccakFRounds n s i = keccakFRounds n t i
  | 0, i, hi => h i hi
  | n + 1, i, _ => by
    rw [keccakFRounds_succ, keccakFRounds_succ]
    exact keccakRoundBV_congr _ (fun j hj => keccakFRounds_congr h n j hj) i

/-- 600 chi rows: the 24 rounds of `Keccak-f[1600]` over the 25 states at `base ..< base + 625`. -/
def emitKeccakF (base : Nat) : List SlabAndRow :=
  (List.range 24).flatMap fun k => roundRows (base + 25 * k) (rcF k)

theorem keccakF_sat_iff (base : Nat) (w : Nat → BitVec 64) :
    (∀ r ∈ emitKeccakF base, r.Sat w) ↔
      ∀ k, k < 24 → ∀ i, i < 25 →
        w (base + 25 * (k + 1) + i) = keccakRoundBV (rcF k) (fun j => w (base + 25 * k + j)) i := by
  constructor
  · intro h k hk i hi
    have e : base + 25 * (k + 1) + i = base + 25 * k + 25 + i := by omega
    rw [e]
    exact (chiRow_sat_iff w _ _ i).1
      (h _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk,
        List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩))
  · intro h r hr
    obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    have e : base + 25 * (k + 1) + i = base + 25 * k + 25 + i := by omega
    have h' := h k (List.mem_range.1 hk) i (List.mem_range.1 hi)
    rw [e] at h'
    exact (chiRow_sat_iff w _ _ i).2 h'

theorem keccakF_rounds_of_rel (base : Nat) (w : Nat → BitVec 64)
    (hr : ∀ k, k < 24 → ∀ i, i < 25 →
      w (base + 25 * (k + 1) + i) = keccakRoundBV (rcF k) (fun j => w (base + 25 * k + j)) i) :
    ∀ n, n ≤ 24 → ∀ i, i < 25 →
      w (base + 25 * n + i) = keccakFRounds n (fun j => w (base + j)) i
  | 0, _, i, _ => by
    show w (base + 25 * 0 + i) = w (base + i)
    rw [Nat.mul_zero, Nat.add_zero]
  | n + 1, hn, i, hi => by
    rw [keccakFRounds_succ, hr n (by omega) i hi]
    exact keccakRoundBV_congr _ (fun j hj => keccakF_rounds_of_rel base w hr n (by omega) j hj) i

/-- The rows of one slot hold: its last state is `keccakF` of its first. -/
def PermOk (w : Nat → BitVec 64) (base : Nat) : Prop := ∀ r ∈ emitKeccakF base, r.Sat w

theorem PermOk.out {w : Nat → BitVec 64} {base : Nat} (h : PermOk w base) :
    ∀ i, i < 25 → w (base + 600 + i) = keccakF (fun j => w (base + j)) i := by
  intro i hi
  have h3 := keccakF_rounds_of_rel base w ((keccakF_sat_iff base w).1 h) 24 (Nat.le_refl _) i hi
  rwa [show base + 25 * 24 + i = base + 600 + i by omega] at h3

/-! ### Agreement with the FIPS 202 reference permutation -/

theorem keccakRC_size : keccakRC.size = 24 := rfl

/-- `keccakFRounds n` is the first `n` reference rounds `Dsig.Emit.MlDsa.keccakRound`. -/
theorem keccakFRounds_bridge (s : Nat → BitVec 64) :
    ∀ n, n ≤ 24 →
      (keccakRC.toList.take n).foldl Dsig.Emit.MlDsa.keccakRound
          (Dsig.Emit.MlDsa.ofBits (stateBits s)) =
        Dsig.Emit.MlDsa.ofBits (stateBits (keccakFRounds n s))
  | 0, _ => rfl
  | n + 1, hn => by
    have hlt : n < keccakRC.toList.length := by simp [keccakRC_size]; omega
    rw [List.take_add_one, List.foldl_append, keccakFRounds_bridge s n (by omega),
      List.getElem?_eq_getElem hlt, Option.toList_some, List.foldl_cons, List.foldl_nil,
      keccakRound_bridge, keccakFRounds_succ]
    congr 3
    unfold rcF
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hlt]
    rfl

/-- **`keccakF` is the FIPS 202 `Keccak-f[1600]`** (`Dsig.Emit.MlDsa.keccakF`) on the same 1600
bits. -/
theorem keccakFArray_bridge (s : Nat → BitVec 64) :
    Dsig.Emit.MlDsa.keccakF (Dsig.Emit.MlDsa.ofBits (stateBits s)) =
      Dsig.Emit.MlDsa.ofBits (stateBits (keccakF s)) := by
  have h : Dsig.Emit.MlDsa.keccakF (Dsig.Emit.MlDsa.ofBits (stateBits s)) =
      keccakRC.toList.foldl Dsig.Emit.MlDsa.keccakRound (Dsig.Emit.MlDsa.ofBits (stateBits s)) :=
    (Array.foldl_toList _).symm
  show _ = Dsig.Emit.MlDsa.ofBits (stateBits (keccakFRounds 24 s))
  rw [h, ← keccakFRounds_bridge s 24 (Nat.le_refl _),
    List.take_of_length_le (by simp [keccakRC_size])]

/-! ## 2. Padding and the absorb linear forms -/

/-- Byte `p` of `msg` padded with the domain byte at `msg.length` and `0x80` at byte `last`. -/
def padAt (msg : List UInt8) (domain : UInt8) (last p : Nat) : UInt8 :=
  byteAt msg p ^^^ (if p = msg.length then domain else 0) ^^^ (if p = last then 0x80 else 0)

/-- The padded `pfx ++ words` differs from the padded `pfx ++ zero words` exactly by the word bits,
placed from bit `8 * pfx.length` on (`SlabKeccak.blockBit_msg` for any final-byte position). -/
theorem blockBit_padAt_msg (pfx : List UInt8) (vs : List (BitVec 64)) (d : UInt8) (last n : Nat) :
    blockBit (padAt (pfx ++ vs.flatMap le8) d last) n =
      (blockBit (padAt (pfx ++ (List.replicate vs.length 0#64).flatMap le8) d last) n ^^
        (decide (8 * pfx.length ≤ n) && wordsBit vs (n - 8 * pfx.length))) := by
  have hlen : (pfx ++ vs.flatMap le8).length =
      (pfx ++ (List.replicate vs.length 0#64).flatMap le8).length := by
    rw [List.length_append, List.length_append, flatMap_le8_length, flatMap_le8_length,
      List.length_replicate]
  unfold blockBit padAt
  rw [hlen]
  simp only [UInt8.toNat_xor, Nat.testBit_xor, byteAt_append]
  by_cases hp : n / 8 < pfx.length
  · have h1 : ¬ 8 * pfx.length ≤ n := by omega
    simp [hp, h1]
  · have h1 : 8 * pfx.length ≤ n := by omega
    have hu : n % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [ite_eq_right hp, ite_eq_right hp, bytes_bit vs _ _ hu,
      bytes_bit (List.replicate vs.length 0#64) _ _ hu, wordsBit_zeros,
      show 8 * (n / 8 - pfx.length) + n % 8 = n - 8 * pfx.length by omega, decide_eq_true h1]
    exact bool_xor3 _ _ _

/-- Limb `g` (bytes `8 g ..< 8 g + 8`) of the padded `pfx ++ LE bytes of msgWords`, as a linear
form. -/
def absorbLinAt (pfx : List UInt8) (msgWords : List Nat) (domain : UInt8) (last g : Nat) :
    SlabLin :=
  ⟨limbOfBytes (padAt (pfx ++ (List.replicate msgWords.length 0#64).flatMap le8) domain last) g,
    absorbTerms g pfx.length msgWords⟩

theorem absorbLinAt_eval (w : Nat → BitVec 64) (pfx : List UInt8) (msgWords : List Nat)
    (domain : UInt8) (last g : Nat) :
    (absorbLinAt pfx msgWords domain last g).eval w =
      limbOfBytes (padAt (pfx ++ (msgWords.map w).flatMap le8) domain last) g := by
  rw [eval_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  show (limbOfBytes (padAt (pfx ++ (List.replicate msgWords.length 0#64).flatMap le8) domain last) g ^^^
    termsXor w (absorbTerms g pfx.length msgWords)).getLsbD i = _
  rw [BitVec.getLsbD_xor, absorbTerms_bit w g i hi, limbOfBytes_bit _ _ _ hi,
    limbOfBytes_bit _ _ _ hi, blockBit_padAt_msg pfx (msgWords.map w), List.length_map]

/-! ## 3. The `KECCAK256` specification -/

/-- Position of the final padding byte of a `len`-byte message: the last byte of its last block. -/
def k256Last (len : Nat) : Nat := 136 * (len / 136) + 135

/-- The `pad10*1` padded message of `KECCAK256` (domain byte `0x01`), zero past its last block. -/
def k256Pad (msg : List UInt8) : Nat → UInt8 := padAt msg 0x01 (k256Last msg.length)

/-- XOR rate block `k` (limbs `17 k ..< 17 k + 17` of `P`) into the rate limbs `0 ..< 17` of `st`. -/
def absorbLimbs (st : Nat → BitVec 64) (P : Nat → UInt8) (k : Nat) : Nat → BitVec 64 :=
  fun j => if j < 17 then st j ^^^ limbOfBytes P (17 * k + j) else st j

/-- The sponge state after absorbing the first `k` rate blocks of `P`. -/
def spongeState (P : Nat → UInt8) : Nat → Nat → BitVec 64
  | 0 => fun _ => 0#64
  | k + 1 => keccakF (absorbLimbs (spongeState P k) P k)

/-- Number of rate blocks of a `len`-byte message. -/
def k256Blocks (len : Nat) : Nat := len / 136 + 1

/-- **`KECCAK256(msg)`**: the first 32 bytes of the state after the last block, 4 LE words. -/
def keccak256Words (msg : List UInt8) : List (BitVec 64) :=
  let s := spongeState (k256Pad msg) (k256Blocks msg.length)
  [s 0, s 1, s 2, s 3]

@[simp] theorem keccak256Words_length (msg : List UInt8) : (keccak256Words msg).length = 4 := rfl

/-! ## 4. Absorbing through permutation slots -/

/-- The 25-limb state a slot chains from: zero, or the output of slot `p`. -/
def prevLin (prev : Option Nat) (j : Nat) : SlabLin :=
  match prev with
  | none => SlabLin.zero
  | some p => SlabLin.word (p + 600 + j)

def prevVal (w : Nat → BitVec 64) (prev : Option Nat) (j : Nat) : BitVec 64 :=
  match prev with
  | none => 0#64
  | some p => w (p + 600 + j)

theorem prevLin_eval (w : Nat → BitVec 64) (prev : Option Nat) (j : Nat) :
    (prevLin prev j).eval w = prevVal w prev j := by
  cases prev with
  | none => rfl
  | some p => exact eval_word w _

/-- Row `j` of absorbing block `k` into the slot at `base`, chaining from `prev`. -/
def spongeRow (pfx : List UInt8) (msgWords : List Nat) (last k : Nat) (prev : Option Nat)
    (base j : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (base + j))
    (if j < 17 then (prevLin prev j).xor (absorbLinAt pfx msgWords 0x01 last (17 * k + j))
     else prevLin prev j)

/-- Absorb rows of blocks `k, k + 1, ...` into the slots `bases`, chaining from `prev`. -/
def spongeRows (pfx : List UInt8) (msgWords : List Nat) (last : Nat) :
    Nat → Option Nat → List Nat → List SlabAndRow
  | _, _, [] => []
  | k, prev, b :: bs =>
    (List.range 25).map (spongeRow pfx msgWords last k prev b) ++
      spongeRows pfx msgWords last (k + 1) (some b) bs

/-- The slot holding the final state. -/
def lastSlot : Option Nat → List Nat → Option Nat
  | prev, [] => prev
  | _, b :: bs => lastSlot (some b) bs

/-- The sponge only needs the two boundaries of a permutation. A coprocessor
can supply this equality without allocating the 23 interior states. -/
def PortOk (w : Nat → BitVec 64) (base : Nat) : Prop :=
  ∀ i, i < 25 → w (base + 600 + i) = keccakF (fun j => w (base + j)) i

theorem spongeRows_sound (w : Nat → BitVec 64) (pfx : List UInt8) (msgWords : List Nat)
    (last : Nat) :
    ∀ (bs : List Nat) (k : Nat) (prev : Option Nat),
      (∀ j, j < 25 →
        prevVal w prev j = spongeState (padAt (pfx ++ (msgWords.map w).flatMap le8) 0x01 last) k j) →
      (∀ b ∈ bs, PortOk w b) →
      (∀ r ∈ spongeRows pfx msgWords last k prev bs, r.Sat w) →
      ∀ j, j < 25 →
        prevVal w (lastSlot prev bs) j =
          spongeState (padAt (pfx ++ (msgWords.map w).flatMap le8) 0x01 last) (k + bs.length) j
  | [], k, prev, hprev, _, _ => fun j hj => by simpa [lastSlot] using hprev j hj
  | b :: bs, k, prev, hprev, hperm, hrows => by
    simp only [spongeRows] at hrows
    rw [forall_mem_append', forall_mem_map_range] at hrows
    obtain ⟨hb, hrest⟩ := hrows
    have hin : ∀ j, j < 25 →
        w (b + j) = absorbLimbs
          (spongeState (padAt (pfx ++ (msgWords.map w).flatMap le8) 0x01 last) k)
          (padAt (pfx ++ (msgWords.map w).flatMap le8) 0x01 last) k j := by
      intro j hj
      have h := hb j hj
      unfold spongeRow at h
      rw [eqLin_sat_iff, eval_word] at h
      unfold absorbLimbs
      by_cases hj17 : j < 17
      · rw [ite_eq_left hj17, eval_xor, prevLin_eval, absorbLinAt_eval] at h
        rw [ite_eq_left hj17, h, hprev j hj]
      · rw [ite_eq_right hj17, prevLin_eval] at h
        rw [ite_eq_right hj17, h, hprev j hj]
    have hout : ∀ j, j < 25 →
        prevVal w (some b) j =
          spongeState (padAt (pfx ++ (msgWords.map w).flatMap le8) 0x01 last) (k + 1) j := by
      intro j hj
      show w (b + 600 + j) = _
      rw [hperm b List.mem_cons_self j hj]
      exact keccakFRounds_congr hin 24 j hj
    have ih := spongeRows_sound w pfx msgWords last bs (k + 1) (some b) hout
      (fun b' hb' => hperm b' (List.mem_cons_of_mem _ hb')) hrest
    intro j hj
    rw [show k + (b :: bs).length = k + 1 + bs.length by simp; omega]
    exact ih j hj

theorem lastSlot_cons_ne (b : Nat) (bs : List Nat) (prev : Option Nat) :
    lastSlot prev (b :: bs) = some ((b :: bs).getLast (List.cons_ne_nil b bs)) := by
  induction bs generalizing b prev with
  | nil => rfl
  | cons c cs ih =>
    show lastSlot (some b) (c :: cs) = _
    rw [ih c (some b), List.getLast_cons (List.cons_ne_nil c cs)]

/-- Output word base of the last slot of `bases`. -/
def outBase (bases : List Nat) : Nat := (bases.getLast?.getD 0) + 600

/-- Absorb `pfx ++ LE(msg)` through the slots `bases` (one per rate block, permutation rows
provided elsewhere); the digest is limbs `0 ..< 4` of the last slot's output. -/
def keccak256SlotsW {n : Nat} (bases : List Nat) (pfx : List UInt8) (msg : WVec n) :
    SlabM (WVec 4) :=
  ⟨fun s =>
    let rows := spongeRows pfx msg.indices (k256Last (pfx.length + 8 * n)) 0 none bases
    let out : WVec 4 := ⟨allocRangeWords (outBase bases) 4, allocRangeWords_length _ 4⟩
    (out, { s with rowsRev := rows.reverse ++ s.rowsRev }),
   fun _ => ⟨Nat.le_refl _, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem keccak256SlotsW_pubIoRev {n : Nat} (bases : List Nat) (pfx : List UInt8)
    (msg : WVec n) (s : SlabSt) :
    ((keccak256SlotsW bases pfx msg).run s).2.pubIoRev = s.pubIoRev := rfl

theorem keccak256PortsW_sound (w : Nat → BitVec 64) {n : Nat} (bases : List Nat)
    (pfx : List UInt8) (msg : WVec n)
    (hlen : bases.length = k256Blocks (pfx.length + 8 * n))
    (hperm : ∀ b ∈ bases, PortOk w b) :
    SlabSound w (keccak256SlotsW bases pfx msg)
      (fun out => out.vals w = keccak256Words (pfx ++ (msg.vals w).flatMap le8)) := ⟨by
  intro s hsat
  have hrows : ∀ r ∈ spongeRows pfx msg.indices (k256Last (pfx.length + 8 * n)) 0 none bases,
      r.Sat w := fun r hr => hsat.1 r (List.mem_append_left _ (List.mem_reverse.mpr hr))
  have hmlen : (pfx ++ (msg.vals w).flatMap le8).length = pfx.length + 8 * n := by
    rw [List.length_append, flatMap_le8_length, msg.vals_length]
  have hpad : k256Pad (pfx ++ (msg.vals w).flatMap le8) =
      padAt (pfx ++ (msg.vals w).flatMap le8) 0x01 (k256Last (pfx.length + 8 * n)) := by
    unfold k256Pad; rw [hmlen]
  have hsp := spongeRows_sound w pfx msg.indices (k256Last (pfx.length + 8 * n)) bases 0 none
    (fun j _ => rfl) hperm hrows
  rw [WVec.map_indices] at hsp
  obtain ⟨b, bs, rfl⟩ : ∃ b bs, bases = b :: bs := by
    cases bases with
    | nil => simp [k256Blocks] at hlen
    | cons b bs => exact ⟨b, bs, rfl⟩
  have hlast := lastSlot_cons_ne b bs none
  have hob : outBase (b :: bs) = (b :: bs).getLast (List.cons_ne_nil b bs) + 600 := by
    simp [outBase, List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]
  have e : ∀ j, j < 4 → w (outBase (b :: bs) + j) =
      spongeState (k256Pad (pfx ++ (msg.vals w).flatMap le8))
        (k256Blocks (pfx ++ (msg.vals w).flatMap le8).length) j := by
    intro j hj
    have h := hsp j (by omega)
    rw [hlast] at h
    simp only [prevVal] at h
    rw [hob, h, Nat.zero_add, hlen, hmlen, hpad]
  show [w (outBase (b :: bs) + 0), w (outBase (b :: bs) + 1), w (outBase (b :: bs) + 2),
    w (outBase (b :: bs) + 3)] = keccak256Words _
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  rfl⟩

theorem keccak256SlotsW_sound (w : Nat → BitVec 64) {n : Nat} (bases : List Nat)
    (pfx : List UInt8) (msg : WVec n)
    (hlen : bases.length = k256Blocks (pfx.length + 8 * n))
    (hperm : ∀ b ∈ bases, PermOk w b) :
    SlabSound w (keccak256SlotsW bases pfx msg)
      (fun out => out.vals w = keccak256Words (pfx ++ (msg.vals w).flatMap le8)) :=
  keccak256PortsW_sound w bases pfx msg hlen (fun b hb => (hperm b hb).out)

/-! ### Flat slots -/

/-- Allocate `nb` fresh 625-word permutation slots and emit their 600 chi rows each. -/
def allocKeccakFSlots (nb : Nat) : SlabM (List Nat) :=
  ⟨fun s =>
    let bases := (List.range nb).map (fun i => s.nextWord + 625 * i)
    (bases, { s with nextWord := s.nextWord + 625 * nb,
                     rowsRev := (bases.flatMap emitKeccakF).reverse ++ s.rowsRev }),
   fun _ => ⟨by dsimp only; omega, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem allocKeccakFSlots_pubIoRev (nb : Nat) (s : SlabSt) :
    ((allocKeccakFSlots nb).run s).2.pubIoRev = s.pubIoRev := rfl

theorem allocKeccakFSlots_sound (w : Nat → BitVec 64) (nb : Nat) :
    SlabSound w (allocKeccakFSlots nb)
      (fun bases => bases.length = nb ∧ ∀ b ∈ bases, PermOk w b) := ⟨by
  intro s hsat
  refine ⟨by simp [allocKeccakFSlots], fun b hb r hr => hsat.1 r ?_⟩
  exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_flatMap.2 ⟨b, hb, hr⟩))⟩

/-- `KECCAK256(pfx ++ LE(msg))` with freshly allocated slots (`625` words and `625` rows per rate
block). -/
def keccak256FlatW {n : Nat} (pfx : List UInt8) (msg : WVec n) : SlabM (WVec 4) := do
  let bases ← allocKeccakFSlots (k256Blocks (pfx.length + 8 * n))
  keccak256SlotsW bases pfx msg

@[simp] theorem keccak256FlatW_pubIoRev {n : Nat} (pfx : List UInt8) (msg : WVec n) (s : SlabSt) :
    ((keccak256FlatW pfx msg).run s).2.pubIoRev = s.pubIoRev := by
  simp [keccak256FlatW]

theorem keccak256FlatW_sound (w : Nat → BitVec 64) {n : Nat} (pfx : List UInt8) (msg : WVec n) :
    SlabSound w (keccak256FlatW pfx msg)
      (fun out => out.vals w = keccak256Words (pfx ++ (msg.vals w).flatMap le8)) := by
  unfold keccak256FlatW
  apply (allocKeccakFSlots_sound w _).step; intro bases ⟨hlen, hperm⟩
  exact keccak256SlotsW_sound w bases pfx msg hlen hperm

/-! ## 5. Byte reversal and 128-bit arithmetic -/

/-- Byte masks: rotating right by `8 r` bytes moves byte `j + r` to byte `j`, which is the byte
reversal's source for `r ≡ 7 - 2 j (mod 8)`. -/
def bsM56 : BitVec 64 := 0x000000FF000000FF#64
def bsM40 : BitVec 64 := 0x0000FF000000FF00#64
def bsM24 : BitVec 64 := 0x00FF000000FF0000#64

/-- Byte reversal of a word: `x.rotateRight 8` already holds bytes 3 and 7; the masks take bytes
`0, 4` from `rotr 56`, `1, 5` from `rotr 40` and `2, 6` from `rotr 24`. -/
def bswap64 (x : BitVec 64) : BitVec 64 :=
  x.rotateRight 8 ^^^ ((x.rotateRight 56 ^^^ x.rotateRight 8) &&& bsM56) ^^^
    ((x.rotateRight 40 ^^^ x.rotateRight 8) &&& bsM40) ^^^
    ((x.rotateRight 24 ^^^ x.rotateRight 8) &&& bsM24)

example : bswap64 0x0102030405060708#64 = 0x0807060504030201#64 := by decide
example : bswap64 0x00000000000003E8#64 = 0xE803000000000000#64 := by decide

theorem xor_cancel_mid (a b : Bool) : (a ^^ (b ^^ a)) = b := by cases a <;> cases b <;> rfl

theorem bswap64_bit (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (bswap64 x).getLsbD i = x.getLsbD (8 * (7 - i / 8) + i % 8) := by
  unfold bswap64
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_rotateRight]
  have : ∀ k, k < 64 → bsM56.getLsbD k = decide (k / 8 = 0 ∨ k / 8 = 4) := by decide
  have h40 : ∀ k, k < 64 → bsM40.getLsbD k = decide (k / 8 = 1 ∨ k / 8 = 5) := by decide
  have h24 : ∀ k, k < 64 → bsM24.getLsbD k = decide (k / 8 = 2 ∨ k / 8 = 6) := by decide
  rw [this i hi, h40 i hi, h24 i hi]
  obtain ⟨q, r, rfl, hr⟩ : ∃ q r, i = 8 * q + r ∧ r < 8 := ⟨i / 8, i % 8, by omega, by omega⟩
  have hq : q < 8 := by omega
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [xor_cancel_mid]

theorem bswap64_le8 (x : BitVec 64) : le8 (bswap64 x) = (le8 x).reverse := by
  have hbyte : ∀ t, t < 8 → byteOf (bswap64 x) t = byteOf x (7 - t) := by
    intro t ht
    apply UInt8.toNat_inj.1
    apply Nat.eq_of_testBit_eq
    intro u
    by_cases hu : u < 8
    · rw [byteOf_bit _ _ _ hu, byteOf_bit _ _ _ hu, bswap64_bit _ _ (by omega)]
      congr 1
      omega
    · have h1 := (byteOf (bswap64 x) t).toNat_lt
      have h2 := (byteOf x (7 - t)).toNat_lt
      have hp : 2 ^ 8 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  simp only [le8, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rw [hbyte 0 (by decide), hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
    hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

/-- `v = bswap64 x` (3 masked words, 4 rows). -/
def bswap64W (x : WWord) : SlabM WWord := do
  let p56 ← allocPrivWord
  let p40 ← allocPrivWord
  let p24 ← allocPrivWord
  let v   ← allocPrivWord
  let r8 := x.shift (.rotr64 8)
  emitRows
    [⟨(x.shift (.rotr64 56)).xor r8, SlabLin.const bsM56, p56.lin⟩,
     ⟨(x.shift (.rotr64 40)).xor r8, SlabLin.const bsM40, p40.lin⟩,
     ⟨(x.shift (.rotr64 24)).xor r8, SlabLin.const bsM24, p24.lin⟩,
     SlabAndRow.eqLin v.lin (((r8.xor p56.lin).xor p40.lin).xor p24.lin)]
  return v

@[simp] theorem bswap64W_pubIoRev (x : WWord) (s : SlabSt) :
    ((bswap64W x).run s).2.pubIoRev = s.pubIoRev := rfl

theorem andRow_sat_iff (w : Nat → BitVec 64) (a b c : SlabLin) :
    (⟨a, b, c⟩ : SlabAndRow).Sat w ↔ c.eval w = a.eval w &&& b.eval w := by
  show (a.eval w &&& b.eval w) ^^^ c.eval w = 0#64 ↔ _
  rw [BitVec.xor_eq_zero_iff]
  exact eq_comm

theorem bswap64W_sound (w : Nat → BitVec 64) (x : WWord) :
    SlabSound w (bswap64W x) (fun v => v.val w = bswap64 (x.val w)) := by
  unfold bswap64W
  apply (allocPrivWord_sound w).step; intro p56 _
  apply (allocPrivWord_sound w).step; intro p40 _
  apply (allocPrivWord_sound w).step; intro p24 _
  apply (allocPrivWord_sound w).step; intro v _
  apply (emitRows_sound w _).step; intro _ hrows
  apply SlabSound.pure
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hrows
  obtain ⟨h56, h40, h24, hv⟩ := hrows
  rw [andRow_sat_iff] at h56 h40 h24
  rw [eqLin_sat_iff] at hv
  simp only [eval_xor, WWord.eval_lin, WWord.eval_shift, eval_const, eval_rotr64] at h56 h40 h24 hv
  rw [hv, h56, h40, h24]
  unfold bswap64
  simp only [show ((8 : UInt8).toNat % 64) = 8 from rfl, show ((56 : UInt8).toNat % 64) = 56 from rfl,
    show ((40 : UInt8).toNat % 64) = 40 from rfl, show ((24 : UInt8).toNat % 64) = 24 from rfl,
    BitVec.xor_assoc]

/-- A 128-bit value carried as two 64-bit limbs. -/
structure W128 where
  hi : WWord
  lo : WWord

def W128.val (a : W128) (w : Nat → BitVec 64) : Nat :=
  (a.hi.val w).toNat * 2 ^ 64 + (a.lo.val w).toNat

theorem W128.val_lt (a : W128) (w : Nat → BitVec 64) : a.val w < 2 ^ 128 := by
  unfold W128.val
  have := (a.hi.val w).isLt
  have := (a.lo.val w).isLt
  omega

def allocPrivW128 : SlabM W128 := do
  let hi ← allocPrivWord
  let lo ← allocPrivWord
  return ⟨hi, lo⟩

@[simp] theorem allocPrivW128_pubIoRev (s : SlabSt) :
    (allocPrivW128.run s).2.pubIoRev = s.pubIoRev := rfl

theorem allocPrivW128_sound (w : Nat → BitVec 64) :
    SlabSound w allocPrivW128 (fun _ => True) := ⟨fun _ _ => trivial⟩

/-- Big-endian bytes of a `uint128` as the two message words `bswap64 hi, bswap64 lo`. -/
def u128BeWords (v : Nat) : List (BitVec 64) :=
  [bswap64 (BitVec.ofNat 64 (v / 2 ^ 64)), bswap64 (BitVec.ofNat 64 v)]

theorem u128BeWords_val (a : W128) (w : Nat → BitVec 64) :
    u128BeWords (a.val w) = [bswap64 (a.hi.val w), bswap64 (a.lo.val w)] := by
  unfold u128BeWords W128.val
  have hl := (a.lo.val w).isLt
  have e1 : ((a.hi.val w).toNat * 2 ^ 64 + (a.lo.val w).toNat) / 2 ^ 64 = (a.hi.val w).toNat := by
    omega
  have e2 : BitVec.ofNat 64 ((a.hi.val w).toNat * 2 ^ 64 + (a.lo.val w).toNat) = a.lo.val w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega
  rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The two big-endian message words of a 128-bit value. -/
def u128BeW (a : W128) : SlabM (WVec 2) := do
  let h ← bswap64W a.hi
  let l ← bswap64W a.lo
  return ⟨[h, l], rfl⟩

@[simp] theorem u128BeW_pubIoRev (a : W128) (s : SlabSt) :
    ((u128BeW a).run s).2.pubIoRev = s.pubIoRev := rfl

theorem u128BeW_sound (w : Nat → BitVec 64) (a : W128) :
    SlabSound w (u128BeW a) (fun m => m.vals w = u128BeWords (a.val w)) := by
  unfold u128BeW
  apply (bswap64W_sound w a.hi).step; intro h hh
  apply (bswap64W_sound w a.lo).step; intro l hl
  apply SlabSound.pure
  rw [u128BeWords_val]
  simp [WVec.vals, hh, hl]

theorem sr63_toNat (c : BitVec 64) : (c >>> 63).toNat = ((c >>> 63).getLsbD 0).toNat := by
  rw [BitVec.getLsbD, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := c.isLt
  have h2 : c.toNat / 2 ^ 63 < 2 := by omega
  rcases (by omega : c.toNat / 2 ^ 63 = 0 ∨ c.toNat / 2 ^ 63 = 1) with h | h <;> simp [h]

theorem sr63_bits (c : BitVec 64) : ∀ i, 0 < i → (c >>> 63).getLsbD i = false := by
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact shr63_bit_succ c j

/-- `s = a + b` over the naturals with `s < 2 ^ 128` (4 words, 5 rows). -/
def add128W (a b : W128) : SlabM W128 := do
  let c1  ← allocPrivWord
  let sLo ← allocPrivWord
  let c2  ← allocPrivWord
  let sHi ← allocPrivWord
  emitRows
    [carryRow a.lo.lin b.lo.lin SlabLin.zero c1.idx,
     SlabAndRow.eqLin sLo.lin ((a.lo.lin.xor b.lo.lin).xor (sl1 c1.idx)),
     carryRow a.hi.lin b.hi.lin (sr63 c1.idx) c2.idx,
     SlabAndRow.eqLin sHi.lin ((a.hi.lin.xor b.hi.lin).xor ((sl1 c2.idx).xor (sr63 c1.idx))),
     topBitRow .always c2.idx 0#64]
  return ⟨sHi, sLo⟩

@[simp] theorem add128W_pubIoRev (a b : W128) (s : SlabSt) :
    ((add128W a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem add128W_sound (w : Nat → BitVec 64) (a b : W128) :
    SlabSound w (add128W a b) (fun s => a.val w + b.val w = s.val w) := by
  unfold add128W
  apply (allocPrivWord_sound w).step; intro c1 _
  apply (allocPrivWord_sound w).step; intro sLo _
  apply (allocPrivWord_sound w).step; intro c2 _
  apply (allocPrivWord_sound w).step; intro sHi _
  apply (emitRows_sound w _).step; intro _ hrows
  apply SlabSound.pure
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hrows
  obtain ⟨hc1, hlo, hc2, hhi, htop⟩ := hrows
  obtain ⟨k1, s1⟩ := carryRow_spec (by rw [eval_zero]; exact zero_bits) hc1
  obtain ⟨k2, s2⟩ := carryRow_spec (by rw [eval_sr63]; exact sr63_bits _) hc2
  have ht := topBitRow_sound htop trivial
  rw [WWord.eval_lin, WWord.eval_lin, eval_zero, show ((0#64).getLsbD 0).toNat = 0 from rfl,
    Nat.add_zero] at k1
  rw [WWord.eval_lin, WWord.eval_lin, eval_zero, BitVec.xor_zero,
    show ((0#64).getLsbD 0).toNat = 0 from rfl, Nat.add_zero] at s1
  rw [WWord.eval_lin, WWord.eval_lin, eval_sr63, ← sr63_toNat] at k2
  rw [WWord.eval_lin, WWord.eval_lin, eval_sr63, ← sr63_toNat] at s2
  rw [eqLin_sat_iff, WWord.eval_lin, eval_xor, eval_xor, WWord.eval_lin, WWord.eval_lin,
    eval_sl1] at hlo
  rw [eqLin_sat_iff, WWord.eval_lin, eval_xor, eval_xor, eval_xor, WWord.eval_lin,
    WWord.eval_lin, eval_sl1, eval_sr63] at hhi
  simp only [WWord.val] at k1 s1 k2 s2 hlo hhi
  rw [← hlo] at s1
  rw [← hhi] at s2
  rw [ht, BitVec.toNat_zero] at k2
  unfold W128.val
  simp only [WWord.val]
  generalize (w c1.idx >>> 63).toNat = K at k1 s2 k2
  have hA := (w a.lo.idx).isLt
  have hB := (w b.lo.idx).isLt
  have hAh := (w a.hi.idx).isLt
  have hBh := (w b.hi.idx).isLt
  by_cases hov : 2 ^ 64 ≤ (w a.lo.idx).toNat + (w b.lo.idx).toNat <;>
  by_cases hov2 : 2 ^ 64 ≤ (w a.hi.idx).toNat + (w b.hi.idx).toNat + K <;>
  simp only [hov, hov2, ↓reduceIte] at k1 k2 <;> omega

/-- `m = allOnes` iff the 128-bit value is non-zero, else `m = 0` (`hi ||| lo` then
`isNonZeroMaskW`: 2 + 2 words, 2 + 2 rows). -/
def nonZero128MaskW (a : W128) : SlabM WWord := do
  let u ← allocPrivWord
  let t ← allocPrivWord
  emitRows [⟨a.hi.lin, a.lo.lin, u.lin⟩,
            SlabAndRow.eqLin t.lin ((a.hi.lin.xor a.lo.lin).xor u.lin)]
  isNonZeroMaskW t

@[simp] theorem nonZero128MaskW_pubIoRev (a : W128) (s : SlabSt) :
    ((nonZero128MaskW a).run s).2.pubIoRev = s.pubIoRev := rfl

theorem nonZero128MaskW_sound (w : Nat → BitVec 64) (a : W128) :
    SlabSound w (nonZero128MaskW a)
      (fun m => m.val w = if a.val w = 0 then 0#64 else BitVec.allOnes 64) := by
  unfold nonZero128MaskW
  apply (allocPrivWord_sound w).step; intro u _
  apply (allocPrivWord_sound w).step; intro t _
  apply (emitRows_sound w _).step; intro _ hrows
  refine (isNonZeroMaskW_sound w t).weaken fun m hm => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hrows
  obtain ⟨hu, ht⟩ := hrows
  rw [andRow_sat_iff] at hu
  rw [eqLin_sat_iff] at ht
  simp only [eval_xor, WWord.eval_lin] at hu ht
  have hor : t.val w = a.hi.val w ||| a.lo.val w := by
    rw [ht, hu]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases (a.hi.val w).getLsbD i <;> cases (a.lo.val w).getLsbD i <;> rfl
  have hz : t.val w = 0#64 ↔ a.val w = 0 := by
    rw [hor]
    unfold W128.val
    constructor
    · intro h
      have h1 : a.hi.val w = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        have := congrArg (fun v => v.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simp [this.1]
      have h2 : a.lo.val w = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        have := congrArg (fun v => v.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simp [this.2]
      rw [h1, h2]; rfl
    · intro h
      have h1 : (a.hi.val w).toNat = 0 := by omega
      have h2 : (a.lo.val w).toNat = 0 := by omega
      rw [BitVec.eq_of_toNat_eq (by rw [h1]; rfl : (a.hi.val w).toNat = (0#64).toNat),
        BitVec.eq_of_toNat_eq (by rw [h2]; rfl : (a.lo.val w).toNat = (0#64).toNat)]
      rfl
  rw [hm]
  by_cases h : a.val w = 0
  · rw [ite_eq_left (hz.2 h), if_pos h]
  · rw [ite_eq_right (fun h' => h (hz.1 h')), if_neg h]

end PanZk.Keccak.Keccak256Slab

#assert_std_axioms
  PanZk.Keccak.Keccak256Slab.keccakFArray_bridge
  PanZk.Keccak.Keccak256Slab.absorbLinAt_eval
  PanZk.Keccak.Keccak256Slab.spongeRows_sound
  PanZk.Keccak.Keccak256Slab.keccak256SlotsW_sound
  PanZk.Keccak.Keccak256Slab.keccak256FlatW_sound
  PanZk.Keccak.Keccak256Slab.bswap64_le8
  PanZk.Keccak.Keccak256Slab.bswap64W_sound
  PanZk.Keccak.Keccak256Slab.u128BeW_sound
  PanZk.Keccak.Keccak256Slab.add128W_sound
  PanZk.Keccak.Keccak256Slab.nonZero128MaskW_sound
