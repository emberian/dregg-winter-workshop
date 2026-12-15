import Dsig.Compiler.SlabDsl
import PanZk.Authmesh.UniformBlindVcSlabEmit

/-!
# Chunked `UniformRowBlock` Keccak bank (`SLBC` v2, lowerable to the Solana `SLIR` verifier)

A bank holds `total` one-block `Keccak-p[1600, 12]` slots. Slot `i` occupies the 325 words
`base + i * stride ..< base + i * stride + 325` (13 states of 25 limbs); words past 325 inside a
slot are unused. Its 300 chi rows are not emitted as flat rows. Instead:

* the 300 rows of one permutation are cut into `Chunk`s (rows `start ..< start + len`), and each
  chunk is one `UniformRowBlock` template over a window of the slot's words;
* the slots are split into consecutive sub-banks (`counts`), and each sub-bank carries one copy of
  every chunk template with `count` = its slot count.

Why chunks and sub-banks, not one block of 300 rows over all slots: the `SLIR` verifier lays every
block out as `2 ^ (⌈log₂ rows⌉ + ⌈log₂ count⌉)` rows inside a `2 ^ 14`-row span, takes at most
`128` refs per block and strides whose odd part is at most `94`. A 300-row template has 325 refs.
One block per round (25 rows, 50 refs) pads each round to 32 rows, and a slot count of 38 pads to
64: `12 * 32 * 64 = 24,576` rows. Chunks of 32 rows (at most 100 refs) and power-of-two sub-banks
pad a slot's 300 chi rows to 304 and waste no instances.

`300 = 28 + 8 * 32 + 16`, so the first chunk has 4 template rows to spare. They pin the capacity
limbs `21 ..< 25` of the input state to zero, and the per-slot absorb rows
(`absorbIntoBankSlotW`) are 21 instead of 25.

`bankBlocks_sat` turns satisfaction of all bank blocks into the facts the circuit bodies use: the
300 chi rows of every slot (`emitTurboShake12OneBlock`) and the pinned capacity limbs.
-/

namespace PanZk.Authmesh.KeccakChunkBank

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open PanZk.Authmesh.PoolSpend
  (nodeTag poolDomain quadNode QuadStep StepWF climb climb_zero climb_one climb_two climb_three
   pathRoot pathIdx)
open PanZk.Authmesh.Pool5Spend
  (four_pow_eq_two_pow digit4_of_two_bits mod_next_four_pow pathIdx_cons_zero)
open PanZk.Authmesh.CoReceiptFill (turboShake1Block32_eq_hash32Lo)

set_option autoImplicit false

/-! ## 1. Chunk templates -/

/-- Chi rows `start ..< start + len` of one permutation (row `n` is round `n / 25`, limb
`n % 25`), plus one row per slot-local word in `cap` pinning that word to zero. -/
structure Chunk where
  start : Nat
  len : Nat
  cap : List Nat := []
  deriving DecidableEq, Repr

/-- First round touched by the chunk. -/
def Chunk.k0 (c : Chunk) : Nat := c.start / 25

/-- First slot-local word of the chunk's window. -/
def Chunk.lo (c : Chunk) : Nat := 25 * c.k0

/-- Window length: the states of the chunk's rounds and the state after its last round. -/
def Chunk.nRefs (c : Chunk) : Nat := 25 * ((c.start + c.len - 1) / 25 - c.k0 + 2)

/-- Chi row `n` of a permutation whose 13 states start at word `b`. -/
def permRow (b n : Nat) : SlabAndRow := chiRow (b + 25 * (n / 25)) (rc12 (n / 25)) (n % 25)

/-- Template rows of chunk `c`: word code `m` names slot-local word `c.lo + m`. -/
def Chunk.rows (c : Chunk) : List SlabAndRow :=
  (List.range c.len).map (fun j =>
      chiRow (25 * ((c.start + j) / 25 - c.k0)) (rc12 ((c.start + j) / 25)) ((c.start + j) % 25)) ++
    c.cap.map (fun m => SlabAndRow.eqLin (SlabLin.word (m - c.lo)) SlabLin.zero)

/-- One `UniformRowBlock`: chunk `c` of `count` slots starting at `base`, `stride` words apart. -/
def chunkBlock (base count stride : Nat) (c : Chunk) : UniformRowBlock where
  count := count
  idxBase := 0
  refs := (List.range c.nRefs).map fun m => BlockRef.affine (base + c.lo + m) stride
  templateAndRows := c.rows
  templateShoutReads := []

theorem chunkBlock_view (base count stride : Nat) (c : Chunk) (r m : Nat) (hm : m < c.nRefs)
    (w : Nat → BitVec 64) :
    (chunkBlock base count stride c).view r w m = w (base + r * stride + (c.lo + m)) := by
  unfold chunkBlock UniformRowBlock.view
  simp only [List.getElem?_map, List.getElem?_range hm, Option.map_some, BlockRef.value]
  congr 1
  omega

/-- Instance `r` of a satisfied chunk block: its chi rows and its capacity pins hold at slot base
`base + r * stride`. -/
theorem chunkBlock_sat (base count stride : Nat) (c : Chunk) (w : Nat → BitVec 64)
    (hblk : (chunkBlock base count stride c).Sat [] w) (r : Nat) (hr : r < count) :
    (∀ n, c.start ≤ n → n < c.start + c.len → (permRow (base + r * stride) n).Sat w) ∧
    (∀ m ∈ c.cap, c.lo ≤ m → m < c.lo + c.nRefs → w (base + r * stride + m) = 0#64) := by
  have hrows := (hblk r hr).1
  have hview := chunkBlock_view base count stride c r
  refine ⟨fun n hlo hhi => ?_, fun m hm hmlo hmhi => ?_⟩
  · have hmem : chiRow (25 * ((c.start + (n - c.start)) / 25 - c.k0))
        (rc12 ((c.start + (n - c.start)) / 25)) ((c.start + (n - c.start)) % 25) ∈ c.rows :=
      List.mem_append_left _ (List.mem_map.2 ⟨n - c.start, List.mem_range.2 (by omega), rfl⟩)
    have hn : c.start + (n - c.start) = n := by omega
    rw [hn] at hmem
    have hsat := (chiRow_sat_iff _ _ _ _).1 (hrows _ hmem)
    have hk0 : c.k0 ≤ n / 25 := by unfold Chunk.k0; omega
    have hkL : n / 25 ≤ (c.start + c.len - 1) / 25 := by omega
    have hfit : ∀ l, l < 50 → 25 * (n / 25 - c.k0) + l < c.nRefs := by
      intro l hl; unfold Chunk.nRefs; omega
    unfold permRow
    rw [chiRow_sat_iff]
    have hl : c.lo + (25 * (n / 25 - c.k0) + 25 + n % 25) =
        25 * (n / 25) + 25 + n % 25 := by unfold Chunk.lo; omega
    rw [hview (25 * (n / 25 - c.k0) + 25 + n % 25) (by have := hfit (25 + n % 25) (by omega); omega),
      hl] at hsat
    have e1 : base + r * stride + 25 * (n / 25) + 25 + n % 25 =
        base + r * stride + (25 * (n / 25) + 25 + n % 25) := by omega
    rw [e1, hsat]
    apply keccakRoundBV_congr
    intro j hj
    rw [hview (25 * (n / 25 - c.k0) + j) (hfit j (by omega))]
    congr 1
    unfold Chunk.lo
    omega
  · have hmem : SlabAndRow.eqLin (SlabLin.word (m - c.lo)) SlabLin.zero ∈ c.rows :=
      List.mem_append_right _ (List.mem_map.2 ⟨m, hm, rfl⟩)
    have hsat := hrows _ hmem
    rw [eqLin_sat_iff, eval_word, eval_zero, hview _ (by omega)] at hsat
    have e : c.lo + (m - c.lo) = m := by omega
    rwa [e] at hsat

/-- The 300 rows of `emitTurboShake12OneBlock base` are `permRow base n`, `n < 300`. -/
theorem emitTurboShake12OneBlock_of_permRows (base : Nat) (w : Nat → BitVec 64)
    (h : ∀ n, n < 300 → (permRow base n).Sat w) :
    ∀ r ∈ emitTurboShake12OneBlock base, r.Sat w := by
  intro r hr
  obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
  have hk' := List.mem_range.1 hk
  have hi' := List.mem_range.1 hi
  have h1 := h (25 * k + i) (by omega)
  have e1 : (25 * k + i) / 25 = k := by omega
  have e2 : (25 * k + i) % 25 = i := by omega
  unfold permRow at h1
  rwa [e1, e2] at h1

/-! ## 2. Sub-banks -/

/-- All blocks of a bank: one copy of every chunk per sub-bank, sub-banks consecutive. -/
def bankBlocks (base stride : Nat) (cs : List Chunk) : List Nat → List UniformRowBlock
  | [] => []
  | n :: ns => cs.map (chunkBlock base n stride) ++ bankBlocks (base + n * stride) stride cs ns

/-- The facts one bank slot gives a circuit body. -/
def BankSlotOk (w : Nat → BitVec 64) (capWords : List Nat) (slotBase : Nat) : Prop :=
  (∀ r ∈ emitTurboShake12OneBlock slotBase, r.Sat w) ∧ ∀ m ∈ capWords, w (slotBase + m) = 0#64

/-- Every row `n < 300` lies in some chunk, and every capacity word lies in its chunk's window. -/
def ChunksCover (cs : List Chunk) : Prop :=
  (∀ n, n < 300 → ∃ c ∈ cs, c.start ≤ n ∧ n < c.start + c.len) ∧
  (∀ c ∈ cs, ∀ m ∈ c.cap, c.lo ≤ m ∧ m < c.lo + c.nRefs)

theorem bankBlocks_sat (stride : Nat) (cs : List Chunk) (hcov : ChunksCover cs)
    (w : Nat → BitVec 64) :
    ∀ (ns : List Nat) (base : Nat), (∀ b ∈ bankBlocks base stride cs ns, b.Sat [] w) →
      ∀ idx, idx < ns.sum → BankSlotOk w (cs.flatMap Chunk.cap) (base + idx * stride)
  | [], _, _, idx, hidx => absurd hidx (by simp)
  | n :: ns, base, hblk, idx, hidx => by
    simp only [List.sum_cons] at hidx
    by_cases hlt : idx < n
    · have hsat : ∀ c ∈ cs, (chunkBlock base n stride c).Sat [] w := fun c hc =>
        hblk _ (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
      refine ⟨emitTurboShake12OneBlock_of_permRows _ w fun k hk => ?_, fun m hm => ?_⟩
      · obtain ⟨c, hc, hlo, hhi⟩ := hcov.1 k hk
        exact (chunkBlock_sat base n stride c w (hsat c hc) idx hlt).1 k hlo hhi
      · obtain ⟨c, hc, hmc⟩ := List.mem_flatMap.1 hm
        obtain ⟨hmlo, hmhi⟩ := hcov.2 c hc m hmc
        exact (chunkBlock_sat base n stride c w (hsat c hc) idx hlt).2 m hmc hmlo hmhi
    · obtain ⟨j, rfl⟩ : ∃ j, idx = n + j := ⟨idx - n, by omega⟩
      have hrest := bankBlocks_sat stride cs hcov w ns (base + n * stride)
        (fun b hb => hblk b (List.mem_append_right _ hb)) j (by omega)
      have e : base + n * stride + j * stride = base + (n + j) * stride := by
        rw [Nat.add_mul]; omega
      rwa [e] at hrest

/-- `(pow2SplitAux k n)`: the binary digits of `n < 2 ^ k` as descending powers of two. -/
def pow2SplitAux : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => if 2 ^ k ≤ n then 2 ^ k :: pow2SplitAux k (n - 2 ^ k) else pow2SplitAux k n

theorem pow2SplitAux_sum : ∀ (k n : Nat), n < 2 ^ k → (pow2SplitAux k n).sum = n
  | 0, n, h => by simp [pow2SplitAux] at h ⊢; omega
  | k + 1, n, h => by
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    unfold pow2SplitAux
    by_cases hk : 2 ^ k ≤ n
    · simp only [hk, ↓reduceIte, List.sum_cons]
      rw [pow2SplitAux_sum k (n - 2 ^ k) (by omega)]
      omega
    · simp only [hk, ↓reduceIte]
      exact pow2SplitAux_sum k n (by omega)

/-- Exact power-of-two sub-bank split of `n < 2 ^ 16` slots (`38 = 32 + 4 + 2`). -/
def pow2Split (n : Nat) : List Nat := pow2SplitAux 16 n

theorem pow2Split_sum (n : Nat) (h : n < 2 ^ 16) : (pow2Split n).sum = n :=
  pow2SplitAux_sum 16 n h

/-! ## 3. The standard 32-row chunking -/

/-- `300 = 28 + 8 * 32 + 16` chi rows. The first chunk also pins capacity limbs `21 ..< 25` of
the input state, filling its 32 template rows (`28 + 4`). Every chunk spans at most 3 rounds, so
at most `100` refs. Per slot: `304` padded rows. -/
def stdChunks : List Chunk :=
  ⟨0, 28, [21, 22, 23, 24]⟩ :: (List.range 8).map (fun c => ⟨28 + 32 * c, 32, []⟩) ++ [⟨284, 16, []⟩]

/-- Capacity limbs a `stdChunks` bank pins to zero; `absorbIntoBankSlotW` absorbs the other 21. -/
def bankCapWords : List Nat := [21, 22, 23, 24]

theorem stdChunks_cover : ChunksCover stdChunks := by
  refine ⟨fun n hn => ?_, ?_⟩
  · by_cases h0 : n < 28
    · exact ⟨⟨0, 28, [21, 22, 23, 24]⟩, by simp [stdChunks], by simp, by simp; omega⟩
    · by_cases h1 : n < 284
      · refine ⟨⟨28 + 32 * ((n - 28) / 32), 32, []⟩, ?_, by simp; omega, by simp; omega⟩
        simp only [stdChunks, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨(n - 28) / 32, by omega, rfl⟩)
      · exact ⟨⟨284, 16, []⟩, by simp [stdChunks], by simp; omega, by simp; omega⟩
  · intro c hc m hm
    simp only [stdChunks, List.mem_cons, List.mem_append, List.mem_map] at hc
    rcases hc with (rfl | ⟨k, _, rfl⟩) | rfl | hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Chunk.lo, Chunk.nRefs, Chunk.k0]
      omega
    · simp at hm
    · simp at hm
    · simp at hc

theorem stdChunks_capWords : stdChunks.flatMap Chunk.cap = bankCapWords := by
  simp [stdChunks, bankCapWords, List.flatMap_cons, List.flatMap_append]

/-! ## 4. Allocation and absorption into a bank slot -/

/-- Allocate `total` slots of `stride` words, returning the bank base word. -/
def allocKeccakBankS (stride total : Nat) : SlabM Nat :=
  ⟨fun s => (s.nextWord, { s with nextWord := s.nextWord + total * stride }),
   fun _ => ⟨by dsimp only; omega, fun _ h => h, ⟨[], by simp⟩⟩⟩

@[simp] theorem allocKeccakBankS_pubIoRev (stride total : Nat) (s : SlabSt) :
    ((allocKeccakBankS stride total).run s).2.pubIoRev = s.pubIoRev := rfl

theorem allocKeccakBankS_fst (stride total : Nat) (s : SlabSt) :
    ((allocKeccakBankS stride total).run s).1 = s.nextWord := rfl

theorem byteAt_of_length_le : ∀ (l : List UInt8) (p : Nat), l.length ≤ p → byteAt l p = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | _ :: bs, p + 1, h => byteAt_of_length_le bs p (by simp at h; omega)

/-- A one-block message of at most 135 bytes leaves the capacity limbs `17 ..< 25` zero. -/
theorem limbOfBytes_padBlock_capacity (msg : List UInt8) (domain : UInt8) (j : Nat)
    (hlen : msg.length ≤ 135) (hj : 17 ≤ j) :
    limbOfBytes (padBlockByte msg domain) j = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [limbOfBytes_bit _ _ _ hi, BitVec.getLsbD_zero]
  unfold blockBit padBlockByte
  have hp : 136 ≤ (64 * j + i) / 8 := by omega
  have h1 : ¬ (64 * j + i) / 8 = msg.length := by omega
  have h2 : ¬ (64 * j + i) / 8 = 135 := by omega
  rw [byteAt_of_length_le msg _ (by omega)]
  simp [h1, h2]

/-- The `21` absorb rows pinning limbs `0 ..< 21` of slot `slotBase` to the padded block of
`pfx ++ LE(msg)`; returns the 4 digest words `slotBase + 300 ..< slotBase + 304`. The 300 chi rows
and the capacity pins of limbs `21 ..< 25` come from the bank blocks. -/
def absorbIntoBankSlotW {n : Nat} (slotBase : Nat) (pfx : List UInt8) (msg : WVec n)
    (domain : UInt8 := 0x1F) : SlabM (WVec 4) :=
  ⟨fun s =>
    let rows := (List.range 21).map (absorbRow slotBase pfx msg.indices domain)
    let out : WVec 4 := ⟨allocRangeWords (slotBase + 300) 4, allocRangeWords_length (slotBase + 300) 4⟩
    (out, { s with rowsRev := rows.reverse ++ s.rowsRev }),
   fun _ => ⟨Nat.le_refl _, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩⟩⟩

@[simp] theorem absorbIntoBankSlotW_pubIoRev {n : Nat} (slotBase : Nat) (pfx : List UInt8)
    (msg : WVec n) (domain : UInt8) (s : SlabSt) :
    ((absorbIntoBankSlotW slotBase pfx msg domain).run s).2.pubIoRev = s.pubIoRev := rfl

theorem absorbIntoBankSlotW_sound (w : Nat → BitVec 64) {n : Nat}
    (slotBase : Nat) (pfx : List UInt8) (msg : WVec n) (domain : UInt8)
    (hlen : pfx.length + 8 * n ≤ 135)
    (hslot : BankSlotOk w bankCapWords slotBase) :
    SlabSound w (absorbIntoBankSlotW slotBase pfx msg domain)
      (fun out => out.vals w = turboShake1Block32 pfx (msg.vals w) domain) := ⟨by
  intro s hsat
  have habs : ∀ j, j < 21 → (absorbRow slotBase pfx msg.indices domain j).Sat w := by
    intro j hj
    exact hsat _ (List.mem_append_left _ (List.mem_reverse.mpr
      (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
  have hmsgLen : (pfx ++ (msg.vals w).flatMap le8).length ≤ 135 := by
    rw [List.length_append, flatMap_le8_length, msg.vals_length]; exact hlen
  have h0' : ∀ j, j < 25 →
      w (slotBase + j) = limbOfBytes
        (padBlockByte (pfx ++ (msg.vals w).flatMap le8) domain) j := by
    intro j hj
    by_cases hj21 : j < 21
    · have ha := (absorbRow_sat_iff w slotBase pfx msg.indices domain j).1 (habs j hj21)
      rwa [WVec.map_indices] at ha
    · rw [limbOfBytes_padBlock_capacity _ domain j hmsgLen (by omega)]
      exact hslot.2 j (by simp only [bankCapWords, List.mem_cons, List.not_mem_nil]; omega)
  have hr := (turboShake12OneBlock_sat_iff slotBase w).1 hslot.1
  have hout : ∀ m, m < 4 →
      w (slotBase + 300 + m) =
        turboShakeOut (pfx ++ (msg.vals w).flatMap le8) domain m := by
    intro m hm
    have h3 := rounds_of_rel slotBase w hr 12 (Nat.le_refl _) m (by omega)
    have he : slotBase + 25 * 12 + m = slotBase + 300 + m := by omega
    rw [he] at h3
    exact h3.trans (keccakRounds_congr h0' 12 m (by omega))
  simp only [absorbIntoBankSlotW, WVec.vals, allocRangeWords, List.map_cons, List.map_nil,
    WWord.val, turboShake1Block32]
  have e0 := hout 0 (by decide)
  have e1 := hout 1 (by decide)
  have e2 := hout 2 (by decide)
  have e3 := hout 3 (by decide)
  simp only [Nat.add_zero] at e0
  rw [e0, e1, e2, e3]
  rfl⟩

/-! ## 5. 4-ary Merkle step over any one-block hash -/

/-- One 4-ary `TurboSHAKE256` Merkle step whose node hash is `h` (inline `turboShake1BlockW`, a
bank slot, ...). With `h = (turboShake1BlockW nodeTag · poolDomain)` it emits exactly the rows
and words of `CoReceiptFill.quadMerkleStepW`. -/
def quadMerkleStepWithW (h : WVec 16 → SlabM (WVec 4)) (leafIdx : WWord) (t : Nat)
    (cur : WVec 4) : SlabM (WVec 4) := do
  let m0 ← allocPrivWord
  let m1 ← allocPrivWord
  let m2 ← allocPrivWord
  let m3 ← allocPrivWord
  let c0 ← allocPrivVec 4
  let c1 ← allocPrivVec 4
  let c2 ← allocPrivVec 4
  let c3 ← allocPrivVec 4
  assertStrictOneHot4 m0 m1 m2 m3
  assertQuadIndexBits leafIdx t m0 m1 m2 m3
  assertGatedEqVec m0 c0 cur
  assertGatedEqVec m1 c1 cur
  assertGatedEqVec m2 c2 cur
  assertGatedEqVec m3 c3 cur
  h (c0 ++w c1 ++w c2 ++w c3)

theorem quadMerkleStepWithW_pubIoRev (h : WVec 16 → SlabM (WVec 4))
    (hpub : ∀ m s, ((h m).run s).2.pubIoRev = s.pubIoRev)
    (leafIdx : WWord) (t : Nat) (cur : WVec 4) (s : SlabSt) :
    ((quadMerkleStepWithW h leafIdx t cur).run s).2.pubIoRev = s.pubIoRev := by
  simp [quadMerkleStepWithW, hpub]

theorem quadMerkleStepWithW_sound (w : Nat → BitVec 64) (h : WVec 16 → SlabM (WVec 4))
    (hh : ∀ m : WVec 16, SlabSound w (h m)
      (fun out => out.vals w = turboShake1Block32 nodeTag (m.vals w) poolDomain))
    (leafIdx : WWord) (t : Nat) (ht : 2 * t + 1 < 64) (cur : WVec 4) :
    SlabSound w (quadMerkleStepWithW h leafIdx t cur)
      (fun out => ∃ s : QuadStep, StepWF s ∧
        out.vals w = climb s (cur.vals w) ∧
        ((leafIdx.val w).toNat / 2 ^ (2 * t)) % 4 = s.1) := by
  unfold quadMerkleStepWithW
  apply (allocPrivWord_sound w).step; intro m0 _
  apply (allocPrivWord_sound w).step; intro m1 _
  apply (allocPrivWord_sound w).step; intro m2 _
  apply (allocPrivWord_sound w).step; intro m3 _
  apply (allocPrivVec_sound w 4).step; intro c0 _
  apply (allocPrivVec_sound w 4).step; intro c1 _
  apply (allocPrivVec_sound w 4).step; intro c2 _
  apply (allocPrivVec_sound w 4).step; intro c3 _
  apply (assertStrictOneHot4_sound w m0 m1 m2 m3).step; intro _ hOneHot
  apply (assertQuadIndexBits_sound w leafIdx t ht m0 m1 m2 m3).step; intro _ ⟨hBit0, hBit1⟩
  apply (assertGatedEqVec_sound w m0 c0 cur).step; intro _ hSel0
  apply (assertGatedEqVec_sound w m1 c1 cur).step; intro _ hSel1
  apply (assertGatedEqVec_sound w m2 c2 cur).step; intro _ hSel2
  apply (assertGatedEqVec_sound w m3 c3 cur).step; intro _ hSel3
  refine (hh (c0 ++w c1 ++w c2 ++w c3)).weaken fun out hHash => ?_
  have hNode : out.vals w = quadNode (c0.vals w) (c1.vals w) (c2.vals w) (c3.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, quadNode, List.append_assoc] using hHash
  have h2t : 2 * t < 64 := by omega
  rcases hOneHot with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · refine ⟨(0, c1.vals w, c2.vals w, c3.vals w),
      ⟨(by decide : (0 : Nat) < 4), c1.vals_length w, c2.vals_length w, c3.vals_length w⟩, ?_, ?_⟩
    · rw [hNode, hSel0 h0, climb_zero]
    · rw [h1, h3] at hBit0; rw [h2, h3] at hBit1
      exact digit4_of_two_bits (leafIdx.val w) t 0 (by decide) ht
        (by simpa using hBit0) (by simpa using hBit1)
  · refine ⟨(1, c0.vals w, c2.vals w, c3.vals w),
      ⟨(by decide : (1 : Nat) < 4), c0.vals_length w, c2.vals_length w, c3.vals_length w⟩, ?_, ?_⟩
    · rw [hNode, hSel1 h1, climb_one]
    · rw [h1, h3, BitVec.xor_zero, BitVec.getLsbD_allOnes, decide_eq_true h2t] at hBit0
      rw [h2, h3] at hBit1
      exact digit4_of_two_bits (leafIdx.val w) t 1 (by decide) ht hBit0 (by simpa using hBit1)
  · refine ⟨(2, c0.vals w, c1.vals w, c3.vals w),
      ⟨(by decide : (2 : Nat) < 4), c0.vals_length w, c1.vals_length w, c3.vals_length w⟩, ?_, ?_⟩
    · rw [hNode, hSel2 h2, climb_two]
    · rw [h1, h3] at hBit0
      rw [h2, h3, BitVec.xor_zero, BitVec.getLsbD_allOnes, decide_eq_true ht] at hBit1
      exact digit4_of_two_bits (leafIdx.val w) t 2 (by decide) ht (by simpa using hBit0) hBit1
  · refine ⟨(3, c0.vals w, c1.vals w, c2.vals w),
      ⟨(by decide : (3 : Nat) < 4), c0.vals_length w, c1.vals_length w, c2.vals_length w⟩, ?_, ?_⟩
    · rw [hNode, hSel3 h3, climb_three]
    · rw [h1, h3, BitVec.zero_xor, BitVec.getLsbD_allOnes, decide_eq_true h2t] at hBit0
      rw [h2, h3, BitVec.zero_xor, BitVec.getLsbD_allOnes, decide_eq_true ht] at hBit1
      exact digit4_of_two_bits (leafIdx.val w) t 3 (by decide) ht hBit0 hBit1

/-- `d` Merkle steps, step `t` hashing with `h t`. -/
theorem quadMerkleClimbWithW_sound (w : Nat → BitVec 64) (d : Nat) (hd : 2 * d < 64)
    (h : Nat → WVec 16 → SlabM (WVec 4))
    (hh : ∀ t, t < d → ∀ m : WVec 16, SlabSound w (h t m)
      (fun out => out.vals w = turboShake1Block32 nodeTag (m.vals w) poolDomain))
    (leafIdx : WWord) (cmIn : WVec 4) :
    SlabSound w
      (foldRangeM d cmIn (fun t cur => quadMerkleStepWithW (h t) leafIdx t cur))
      (fun rootW => ∃ ps : List QuadStep,
        ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧
        rootW.vals w = pathRoot ps (cmIn.vals w) ∧
        (leafIdx.val w).toNat % 2 ^ (2 * d) = pathIdx ps 0) := by
  refine foldRangeM_sound d cmIn
    (fun t cur => quadMerkleStepWithW (h t) leafIdx t cur)
    (fun t cur => ∃ ps : List QuadStep,
      ps.length = t ∧ (∀ s ∈ ps, StepWF s) ∧
      cur.vals w = pathRoot ps (cmIn.vals w) ∧
      (leafIdx.val w).toNat % 2 ^ (2 * t) = pathIdx ps 0)
    ⟨[], rfl, (fun _ h => nomatch h), rfl, by simp [pathIdx, Nat.mod_one]⟩
    (fun t cur ht ⟨ps, hlen, hwf, hcur, hmod⟩ => ?_)
  refine (quadMerkleStepWithW_sound w (h t) (hh t ht) leafIdx t (by omega) cur).weaken
    fun next ⟨s, hs, hstep, hdig⟩ => ?_
  refine ⟨s :: ps, by simp [hlen], ?_, hstep.trans (congrArg (climb s) hcur), ?_⟩
  · intro s' hs'
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact hs
    · exact hwf s' hs'
  · rw [pathIdx_cons_zero, hlen, four_pow_eq_two_pow, ← hmod, ← hdig]
    exact mod_next_four_pow (leafIdx.val w).toNat t

end PanZk.Authmesh.KeccakChunkBank

#assert_std_axioms
  PanZk.Authmesh.KeccakChunkBank.chunkBlock_sat
  PanZk.Authmesh.KeccakChunkBank.emitTurboShake12OneBlock_of_permRows
  PanZk.Authmesh.KeccakChunkBank.bankBlocks_sat
  PanZk.Authmesh.KeccakChunkBank.pow2Split_sum
  PanZk.Authmesh.KeccakChunkBank.stdChunks_cover
  PanZk.Authmesh.KeccakChunkBank.limbOfBytes_padBlock_capacity
  PanZk.Authmesh.KeccakChunkBank.absorbIntoBankSlotW_sound
  PanZk.Authmesh.KeccakChunkBank.quadMerkleStepWithW_sound
  PanZk.Authmesh.KeccakChunkBank.quadMerkleClimbWithW_sound
