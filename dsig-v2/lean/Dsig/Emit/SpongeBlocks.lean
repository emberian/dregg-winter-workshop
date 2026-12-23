import Dsig.Emit.Duplex

/-! # `Dsig.Emit.SpongeBlocks` — a sponge call as a chain of block permutations

`spongeWith F msg dom n` (Keccak-256 at `F = keccakF1600, dom = 0x01`, TurboSHAKE256 at
`F = keccakP12`) absorbs the message byte by byte and permutes whenever the rate fills. A proof
system that commits to a table of permutations sees the same computation block by block: block `b`
of the padded message (`padBlockByte`: the message, then `dom`, zeros and `0x80` at byte 135 of
the last block) is xored into the rate of the previous permutation's output (`xorRate`), from the
zero state, and an `n ≤ 136` byte digest is the first `n` bytes of the last output.
`spongeWith_bytes` states that the two agree for every permutation `F`; `stateBit_xorRate` and `state_ext` let a statement about a
table's bits (bit `n = 64 l + z` is bit `z` of lane `l`, `stateBit`) be read as one about states.
-/

namespace Dsig.Emit

open Dsig.Emit.Duplex (absorbWith squeezeWith spongeWith)

set_option autoImplicit false

/-- Bit `n = 64 l + z` of a state: bit `z` of lane `l` (byte `c` of the state is bits
`8 c .. 8 c + 8`). -/
def stateBit (s : KeccakState) (n : Nat) : Bool :=
  (getLaneKs s (n / 64)).toBitVec.getLsbD (n % 64)

/-- Byte `c` of a state, as the sponge squeezes it. -/
def stateByte (s : KeccakState) (c : Nat) : UInt8 :=
  ((getLaneKs s (c / 8)) >>> (((c % 8) * 8).toUInt64)).toUInt8

/-- XOR the block `blk` (byte `pos < 136` at `blk pos`) into the rate of `s`. -/
def xorRate (s : KeccakState) (blk : Nat → UInt8) : KeccakState :=
  (List.range keccakRate).foldl (fun acc pos => xorByteKs acc pos (blk pos)) s

/-- Byte `pos` of block `b` of the padded message: the message, then the domain byte, zeros, and
`0x80` xored into byte 135 of the last block. -/
def padBlockByte (msg : List UInt8) (dom : UInt8) (b pos : Nat) : UInt8 :=
  if 136 * b + pos < msg.length then msg.getD (136 * b + pos) 0
  else (if 136 * b + pos == msg.length then dom else 0) ^^^ (if pos == 135 then 0x80 else 0)

/-- The states after the first `k` blocks of the padded message, from the zero state. -/
def blockStates (F : KeccakState → KeccakState) (msg : List UInt8) (dom : UInt8) (k : Nat) :
    KeccakState :=
  (List.range k).foldl (fun st b => F (xorRate st (padBlockByte msg dom b))) {}

/-- The sponge as `msg.length / 136 + 1` block permutations. -/
def blockSponge (F : KeccakState → KeccakState) (msg : List UInt8) (dom : UInt8) : KeccakState :=
  blockStates F msg dom (msg.length / 136 + 1)

theorem blockStates_succ (F : KeccakState → KeccakState) (msg : List UInt8) (dom : UInt8) (k : Nat) :
    blockStates F msg dom (k + 1) = F (xorRate (blockStates F msg dom k) (padBlockByte msg dom k)) := by
  unfold blockStates
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem blockStates_zero (F : KeccakState → KeccakState) (msg : List UInt8) (dom : UInt8) :
    blockStates F msg dom 0 = {} := rfl

/-! ## Bits of a state -/

theorem getLaneKs_xorLaneKs (s : KeccakState) (lane l : Nat) (v : UInt64)
    (hlane : lane < 25) (hl : l < 25) :
    getLaneKs (xorLaneKs s lane v) l = if l = lane then getLaneKs s l ^^^ v else getLaneKs s l := by
  match lane, hlane with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _
  | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
  | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ =>
    match l, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _
    | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
    | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
    | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
    | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
    | _ + 25, h => omega
  | _ + 25, h => omega

theorem getLane_empty' (m : Nat) : getLaneKs {} m = 0 := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | _ + 24 => rfl

theorem stateBit_empty (n : Nat) : stateBit {} n = false := by
  simp [stateBit, getLane_empty']

private theorem toBitVec_shl64' (x r : UInt64) (h : r.toNat < 64) :
    (x <<< r).toBitVec = x.toBitVec <<< r.toNat := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod]
  exact congrArg _ (Nat.mod_eq_of_lt h)

theorem stateBit_xorByteKs (s : KeccakState) (pos : Nat) (hpos : pos < 136) (b : UInt8)
    (l z : Nat) (hl : l < 25) (hz : z < 64) :
    stateBit (xorByteKs s pos b) (64 * l + z) =
      if l = pos / 8 ∧ z / 8 = pos % 8 then stateBit s (64 * l + z) ^^ b.toNat.testBit (z % 8)
      else stateBit s (64 * l + z) := by
  unfold stateBit xorByteKs
  have hDiv : (64 * l + z) / 64 = l := by omega
  have hMod : (64 * l + z) % 64 = z := by omega
  rw [hDiv, hMod, getLaneKs_xorLaneKs s (pos / 8) l _ (by omega) hl]
  by_cases hlEq : l = pos / 8
  · subst hlEq
    simp only [↓reduceIte, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
    have hShLt : ((pos % 8) * 8).toUInt64.toNat = (pos % 8) * 8 := by
      have : (pos % 8) * 8 < 2 ^ 64 := by omega
      simp [Nat.mod_eq_of_lt this]
    have hSh64 : ((pos % 8) * 8).toUInt64.toNat < 64 := by rw [hShLt]; omega
    have hShBit : (b.toUInt64 <<< ((pos % 8) * 8).toUInt64).toBitVec.getLsbD z =
        if z / 8 = pos % 8 then b.toNat.testBit (z % 8) else false := by
      rw [toBitVec_shl64' _ _ hSh64, BitVec.getLsbD_shiftLeft, hShLt]
      by_cases hIn : z / 8 = pos % 8
      · have hge : (pos % 8) * 8 ≤ z := by omega
        have hSub : z - (pos % 8) * 8 = z % 8 := by omega
        simp only [hIn, ↓reduceIte, hz, decide_eq_false_iff_not.mpr (Nat.not_lt.mpr hge), Bool.not_false,
          hSub]
        show b.toUInt64.toNat.testBit (z % 8) = b.toNat.testBit (z % 8)
        simp
      · simp only [hIn, ↓reduceIte]
        by_cases hlt : z < (pos % 8) * 8
        · simp [hlt]
        · have hbig : 8 ≤ z - (pos % 8) * 8 := by omega
          simp only [hz, decide_eq_false_iff_not.mpr hlt, Bool.not_false]
          show b.toUInt64.toNat.testBit (z - (pos % 8) * 8) = false
          have hblt : b.toUInt64.toNat < 2 ^ 8 := by
            have := b.toBitVec.isLt
            simpa using this
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hblt (Nat.pow_le_pow_right (by decide) hbig))
    rw [hShBit]
    by_cases hIn : z / 8 = pos % 8 <;> simp [hIn]
  · simp [hlEq]

private theorem stateBit_xorRate_range (s : KeccakState) (blk : Nat → UInt8) :
    ∀ (m : Nat), m ≤ 136 → ∀ l < 25, ∀ z < 64,
      stateBit ((List.range m).foldl (fun acc pos => xorByteKs acc pos (blk pos)) s) (64 * l + z) =
        if 8 * l + z / 8 < m then stateBit s (64 * l + z) ^^ (blk (8 * l + z / 8)).toNat.testBit (z % 8)
        else stateBit s (64 * l + z)
  | 0, _, l, _, z, _ => by simp
  | m + 1, hm, l, hl, z, hz => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      stateBit_xorByteKs _ m (by omega) (blk m) l z hl hz,
      stateBit_xorRate_range s blk m (by omega) l hl z hz]
    by_cases heq : 8 * l + z / 8 = m
    · have h1 : l = m / 8 ∧ z / 8 = m % 8 := by omega
      have h2 : ¬ (8 * l + z / 8 < m) := by omega
      have h3 : 8 * l + z / 8 < m + 1 := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
          ite_eq_left_of_eq_true _ _ (eq_true h3), heq]
    · have h1 : ¬ (l = m / 8 ∧ z / 8 = m % 8) := by omega
      have hlt : (8 * l + z / 8 < m) ↔ (8 * l + z / 8 < m + 1) := by omega
      simp only [h1, ↓reduceIte, hlt]

/-- Xoring a block changes the rate bits (lanes `0 .. 17`) by the block's bits and nothing else. -/
theorem stateBit_xorRate (s : KeccakState) (blk : Nat → UInt8) (l z : Nat) (hl : l < 25) (hz : z < 64) :
    stateBit (xorRate s blk) (64 * l + z) =
      if l < 17 then stateBit s (64 * l + z) ^^ (blk (8 * l + z / 8)).toNat.testBit (z % 8)
      else stateBit s (64 * l + z) := by
  unfold xorRate keccakRate
  rw [stateBit_xorRate_range s blk 136 (Nat.le_refl _) l hl z hz]
  have hiff : (8 * l + z / 8 < 136) ↔ l < 17 := by omega
  simp only [hiff]

/-- Two states with the same 1600 bits are equal. -/
theorem state_ext (s₁ s₂ : KeccakState) (h : ∀ n < 1600, stateBit s₁ n = stateBit s₂ n) : s₁ = s₂ := by
  have hLane : ∀ l < 25, getLaneKs s₁ l = getLaneKs s₂ l := by
    intro l hl
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    have hn := h (64 * l + z) (by omega)
    unfold stateBit at hn
    rwa [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega] at hn
  cases s₁; cases s₂
  have h0 := hLane 0 (by decide); have h1 := hLane 1 (by decide); have h2 := hLane 2 (by decide)
  have h3 := hLane 3 (by decide); have h4 := hLane 4 (by decide); have h5 := hLane 5 (by decide)
  have h6 := hLane 6 (by decide); have h7 := hLane 7 (by decide); have h8 := hLane 8 (by decide)
  have h9 := hLane 9 (by decide); have h10 := hLane 10 (by decide); have h11 := hLane 11 (by decide)
  have h12 := hLane 12 (by decide); have h13 := hLane 13 (by decide); have h14 := hLane 14 (by decide)
  have h15 := hLane 15 (by decide); have h16 := hLane 16 (by decide); have h17 := hLane 17 (by decide)
  have h18 := hLane 18 (by decide); have h19 := hLane 19 (by decide); have h20 := hLane 20 (by decide)
  have h21 := hLane 21 (by decide); have h22 := hLane 22 (by decide); have h23 := hLane 23 (by decide)
  have h24 := hLane 24 (by decide)
  simp only [getLaneKs] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  subst_vars; rfl

/-- Bit `j < 8` of byte `c` of a state is its bit `8 c + j`. -/
theorem stateByte_testBit (s : KeccakState) (c j : Nat) (hj : j < 8) :
    (stateByte s c).toNat.testBit j = stateBit s (8 * c + j) := by
  unfold stateByte stateBit
  have hDiv : (8 * c + j) / 64 = c / 8 := by omega
  have hMod : (8 * c + j) % 64 = 8 * (c % 8) + j := by omega
  rw [hDiv, hMod]
  have hShNat : (((c % 8) * 8).toUInt64).toNat = (c % 8) * 8 := by
    have : (c % 8) * 8 < 2 ^ 64 := by omega
    simp [Nat.mod_eq_of_lt this]
  generalize getLaneKs s (c / 8) = lane
  rw [show (lane >>> ((c % 8) * 8).toUInt64).toUInt8.toNat =
      (lane >>> ((c % 8) * 8).toUInt64).toNat % (2 ^ 8) by rfl]
  rw [Nat.testBit_mod_two_pow, show decide (j < 8) = true by simp [hj], Bool.true_and]
  show (lane >>> ((c % 8) * 8).toUInt64).toBitVec.getLsbD j = lane.toBitVec.getLsbD (8 * (c % 8) + j)
  have hUshr : (lane >>> ((c % 8) * 8).toUInt64).toBitVec = lane.toBitVec >>> ((c % 8) * 8) := by
    rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod,
      show (64 : BitVec 64).toNat = 64 by decide]
    have hlt : ((c % 8) * 8).toUInt64.toBitVec.toNat = (c % 8) * 8 := hShNat
    rw [hlt, Nat.mod_eq_of_lt (by omega)]
  rw [hUshr, BitVec.getLsbD_ushiftRight, Nat.mul_comm]

/-! ## Absorbing block by block -/

private theorem xorByteKs_twice (s : KeccakState) (pos : Nat) (hpos : pos < 136) (a b : UInt8) :
    xorByteKs (xorByteKs s pos a) pos b = xorByteKs s pos (a ^^^ b) := by
  apply state_ext
  intro n hn
  have h1 := stateBit_xorByteKs (xorByteKs s pos a) pos hpos b (n / 64) (n % 64) (by omega) (Nat.mod_lt _ (by decide))
  have h2 := stateBit_xorByteKs s pos hpos a (n / 64) (n % 64) (by omega) (Nat.mod_lt _ (by decide))
  have h3 := stateBit_xorByteKs s pos hpos (a ^^^ b) (n / 64) (n % 64) (by omega) (Nat.mod_lt _ (by decide))
  rw [show 64 * (n / 64) + n % 64 = n by omega] at h1 h2 h3
  rw [h1, h2, h3]
  split
  · have hx : (a ^^^ b).toNat.testBit (n % 64 % 8) = (a.toNat.testBit (n % 64 % 8) ^^ b.toNat.testBit (n % 64 % 8)) := by
      show (a ^^^ b).toBitVec.getLsbD (n % 64 % 8) = (a.toBitVec.getLsbD (n % 64 % 8) ^^ b.toBitVec.getLsbD (n % 64 % 8))
      rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor]
    rw [hx, Bool.xor_assoc]
  · rfl

private theorem absorbWith_lt_rate (F : KeccakState → KeccakState) :
    ∀ (xs : List UInt8) (st : KeccakState) (pos : Nat), pos + xs.length < 136 →
      absorbWith F xs st pos =
        ((List.range xs.length).foldl (fun acc j => xorByteKs acc (pos + j) (xs.getD j 0)) st,
         pos + xs.length)
  | [], st, pos, _ => by simp [absorbWith]
  | x :: xs, st, pos, hlt => by
    simp only [List.length_cons] at hlt ⊢
    unfold absorbWith keccakRate
    dsimp only
    have hne : (pos + 1 == 136) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [absorbWith_lt_rate F xs (xorByteKs st pos x) (pos + 1) (by omega)]
    refine Prod.ext ?_ (by omega)
    have hRange : List.range (xs.length + 1) = 0 :: (List.range xs.length).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hRange, List.foldl_cons, List.foldl_map]
    simp only [Nat.add_zero, List.getD_cons_zero]
    have hCon : ∀ (l : List Nat) (acc : KeccakState),
        l.foldl (fun a j => xorByteKs a (pos + 1 + j) (xs.getD j 0)) acc =
        l.foldl (fun a j => xorByteKs a (pos + (j + 1)) ((x :: xs).getD (j + 1) 0)) acc := by
      intro l acc
      induction l generalizing acc with
      | nil => rfl
      | cons j js ih =>
        simp only [List.foldl_cons, List.getD_cons_succ, show pos + 1 + j = pos + (j + 1) by omega]
        exact ih _
    exact hCon (List.range xs.length) (xorByteKs st pos x)

/-- A full block is xored into the rate and permuted. -/
theorem absorbWith_full_block (F : KeccakState → KeccakState) (xs : List UInt8) (st : KeccakState)
    (hLen : 136 ≤ xs.length) :
    absorbWith F xs st 0 = absorbWith F (xs.drop 136) (F (xorRate st (fun pos => xs.getD pos 0))) 0 := by
  have hStep : ∀ (k : Nat) (rem : List UInt8) (acc : KeccakState),
      k < 136 → 136 - k ≤ rem.length →
      absorbWith F rem acc k =
        absorbWith F (rem.drop (136 - k))
          (F ((List.range (136 - k)).foldl (fun a j => xorByteKs a (k + j) (rem.getD j 0)) acc)) 0 := by
    intro k
    induction hRem : (136 - k) generalizing k with
    | zero => intro _ _ hk _; omega
    | succ d ih =>
      intro rem acc hk hlen
      cases rem with
      | nil => simp at hlen
      | cons b bs =>
        have hStep1 : absorbWith F (b :: bs) acc k =
            if k + 1 == 136 then absorbWith F bs (F (xorByteKs acc k b)) 0
            else absorbWith F bs (xorByteKs acc k b) (k + 1) := rfl
        rw [hStep1]
        by_cases hd : d = 0
        · subst hd
          have hk135 : k = 135 := by omega
          subst hk135
          simp [List.range_one]
        · have hne : (k + 1 == 136) = false := beq_eq_false_iff_ne.mpr (by omega)
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hSub := ih (k + 1) (by omega) bs (xorByteKs acc k b) (by omega) (by simp at hlen; omega)
          rw [hSub]
          have hDrop : (b :: bs).drop (d + 1) = bs.drop d := rfl
          rw [hDrop]
          congr 2
          rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
          simp only [Nat.add_zero, List.getD_cons_zero]
          have hCon : ∀ (l : List Nat) (a : KeccakState),
              l.foldl (fun a j => xorByteKs a (k + 1 + j) (bs.getD j 0)) a =
              l.foldl (fun a j => xorByteKs a (k + (j + 1)) ((b :: bs).getD (j + 1) 0)) a := by
            intro l a
            induction l generalizing a with
            | nil => rfl
            | cons j js ih2 =>
              simp only [List.foldl_cons, List.getD_cons_succ, show k + 1 + j = k + (j + 1) by omega]
              exact ih2 _
          exact hCon (List.range d) (xorByteKs acc k b)
  simpa [xorRate, keccakRate] using hStep 0 xs st (by decide) hLen

private theorem xorRate_pad_last (st : KeccakState) (rem : List UInt8) (hLen : rem.length < 136) (dom : UInt8) :
    xorByteKs (xorByteKs ((List.range rem.length).foldl (fun acc j => xorByteKs acc j (rem.getD j 0)) st) rem.length dom) 135 0x80 =
      xorRate st (padBlockByte rem dom 0) := by
  apply state_ext
  intro n hn
  let l := n / 64
  let z := n % 64
  have hl : l < 25 := by omega
  have hz : z < 64 := Nat.mod_lt _ (by decide)
  have hne : 64 * l + z = n := by omega
  rw [← hne]
  rw [stateBit_xorByteKs _ 135 (by decide) 0x80 l z hl hz,
      stateBit_xorByteKs _ rem.length hLen dom l z hl hz,
      stateBit_xorRate_range st (fun j => rem.getD j 0) rem.length (by omega) l hl z hz,
      stateBit_xorRate st _ l z hl hz]
  unfold padBlockByte
  simp only [Nat.mul_zero, Nat.zero_add]
  by_cases hl17 : l < 17
  · simp only [hl17, ↓reduceIte]
    let p := 8 * l + z / 8
    have h135 : (l = 135 / 8 ∧ z / 8 = 135 % 8) ↔ p = 135 := by omega
    have hrem : (l = rem.length / 8 ∧ z / 8 = rem.length % 8) ↔ p = rem.length := by omega
    by_cases hlt : p < rem.length
    · have hne1 : ¬ (l = 135 / 8 ∧ z / 8 = 135 % 8) := by rw [h135]; omega
      have hne2 : ¬ (l = rem.length / 8 ∧ z / 8 = rem.length % 8) := by rw [hrem]; omega
      simp [hne1, hne2, hlt, p]
    · have hlt' : ¬ (8 * l + z / 8 < rem.length) := hlt
      simp only [hlt', ↓reduceIte]
      by_cases hp135 : p = 135 <;> by_cases hprem : p = rem.length
      · have hc1 : l = 135 / 8 ∧ z / 8 = 135 % 8 := h135.mpr hp135
        have hc2 : l = rem.length / 8 ∧ z / 8 = rem.length % 8 := hrem.mpr hprem
        have hx : (dom ^^^ 0x80).toNat.testBit (z % 8) =
            (dom.toNat.testBit (z % 8) ^^ (0x80 : UInt8).toNat.testBit (z % 8)) := by
          show (dom ^^^ 0x80).toBitVec.getLsbD (z % 8) =
            (dom.toBitVec.getLsbD (z % 8) ^^ (0x80 : UInt8).toBitVec.getLsbD (z % 8))
          rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor]
        have hEq1 : (8 * l + z / 8 == 135) = true := beq_iff_eq.mpr hp135
        have hEq2 : (8 * l + z / 8 == rem.length) = true := beq_iff_eq.mpr hprem
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2), hEq1, hEq2]
        simp [hx]
      · have hc1 : l = 135 / 8 ∧ z / 8 = 135 % 8 := h135.mpr hp135
        have hc2 : ¬ (l = rem.length / 8 ∧ z / 8 = rem.length % 8) := mt hrem.mp hprem
        have hEq1 : (8 * l + z / 8 == 135) = true := beq_iff_eq.mpr hp135
        have hNe2 : (8 * l + z / 8 == rem.length) = false := beq_eq_false_iff_ne.mpr hprem
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2), hEq1, hNe2]
        simp
      · have hc1 : ¬ (l = 135 / 8 ∧ z / 8 = 135 % 8) := mt h135.mp hp135
        have hc2 : l = rem.length / 8 ∧ z / 8 = rem.length % 8 := hrem.mpr hprem
        have hNe1 : (8 * l + z / 8 == 135) = false := beq_eq_false_iff_ne.mpr hp135
        have hEq2 : (8 * l + z / 8 == rem.length) = true := beq_iff_eq.mpr hprem
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2), hNe1, hEq2]
        simp
      · have hc1 : ¬ (l = 135 / 8 ∧ z / 8 = 135 % 8) := mt h135.mp hp135
        have hc2 : ¬ (l = rem.length / 8 ∧ z / 8 = rem.length % 8) := mt hrem.mp hprem
        have hNe1 : (8 * l + z / 8 == 135) = false := beq_eq_false_iff_ne.mpr hp135
        have hNe2 : (8 * l + z / 8 == rem.length) = false := beq_eq_false_iff_ne.mpr hprem
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2), hNe1, hNe2]
        simp
  · have h1 : ¬ (l = 135 / 8 ∧ z / 8 = 135 % 8) := by omega
    have h2 : ¬ (l = rem.length / 8 ∧ z / 8 = rem.length % 8) := by omega
    have h3 : ¬ (8 * l + z / 8 < rem.length) := by omega
    simp [hl17, h1, h2, h3]

/-- Block `b + 1` of a message is block `b` of the message past its first 136 bytes. -/
private theorem padBlockByte_drop (msg : List UInt8) (dom : UInt8) (b : Nat) (hm : 136 ≤ msg.length) :
    padBlockByte (msg.drop 136) dom b = padBlockByte msg dom (b + 1) := by
  funext pos
  unfold padBlockByte
  simp only [List.length_drop]
  have h1 : (136 * b + pos < msg.length - 136) ↔ (136 * (b + 1) + pos < msg.length) := by omega
  have h2 : (136 * b + pos == msg.length - 136) = (136 * (b + 1) + pos == msg.length) := by
    by_cases he : 136 * b + pos = msg.length - 136
    · have he2 : 136 * (b + 1) + pos = msg.length := by omega
      rw [beq_iff_eq.mpr he, beq_iff_eq.mpr he2]
    · have he2 : 136 * (b + 1) + pos ≠ msg.length := by omega
      rw [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr he2]
  by_cases hlt : 136 * (b + 1) + pos < msg.length
  · simp only [h1.mpr hlt, hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [show 136 + (136 * b + pos) = 136 * (b + 1) + pos by omega]
  · simp only [mt h1.mp hlt, hlt, ↓reduceIte, h2]

private theorem foldl_congr' {α β : Type} (l : List α) (acc : β) (f g : β → α → β)
    (h : ∀ acc b, f acc b = g acc b) : l.foldl f acc = l.foldl g acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, h]; exact ih _

private theorem absorb_eq_blocks (F : KeccakState → KeccakState) (dom : UInt8) :
    ∀ (k : Nat) (msg : List UInt8) (st : KeccakState), msg.length / 136 = k →
      F (xorByteKs (xorByteKs (absorbWith F msg st 0).1 (absorbWith F msg st 0).2 dom) 135 0x80) =
        (List.range (k + 1)).foldl (fun acc b => F (xorRate acc (padBlockByte msg dom b))) st
  | 0, msg, st, hk => by
    have hlt : msg.length < 136 := by omega
    simp only [Nat.zero_add, List.range_one, List.foldl_cons, List.foldl_nil]
    rw [absorbWith_lt_rate F msg st 0 (by omega)]
    simp only [Nat.zero_add]
    exact congrArg F (xorRate_pad_last st msg hlt dom)
  | k + 1, msg, st, hk => by
    have hge : 136 ≤ msg.length := by omega
    rw [absorbWith_full_block F msg st hge]
    have hDropLen : (msg.drop 136).length / 136 = k := by simp; omega
    rw [absorb_eq_blocks F dom k (msg.drop 136) _ hDropLen]
    rw [List.range_succ_eq_map (n := k + 1), List.foldl_cons, List.foldl_map]
    have hX0 : xorRate st (fun pos => msg.getD pos 0) = xorRate st (padBlockByte msg dom 0) := by
      apply state_ext
      intro n hn
      have h1 := stateBit_xorRate st (fun pos => msg.getD pos 0) (n / 64) (n % 64) (by omega) (Nat.mod_lt _ (by decide))
      have h2 := stateBit_xorRate st (padBlockByte msg dom 0) (n / 64) (n % 64) (by omega) (Nat.mod_lt _ (by decide))
      rw [show 64 * (n / 64) + n % 64 = n by omega] at h1 h2
      rw [h1, h2]
      by_cases hl : n / 64 < 17
      · have hp : 8 * (n / 64) + (n % 64) / 8 < msg.length := by omega
        simp [hl, padBlockByte, hp]
      · simp [hl]
    rw [hX0]
    exact foldl_congr' _ _ _ _ (fun acc b => by rw [padBlockByte_drop msg dom b hge])

/-- Bytes squeezed within the rate are the state's bytes. -/
theorem squeezeWith_bytes (F : KeccakState → KeccakState) (st : KeccakState) :
    ∀ (m pos : Nat), pos + m ≤ 136 →
      squeezeWith F m pos st = (List.range m).map (fun j => stateByte st (pos + j))
  | 0, _, _ => rfl
  | m + 1, pos, hle => by
    unfold squeezeWith keccakRate
    dsimp only
    have hne : (pos + 1 == 136 && decide (m > 0)) = false := by
      cases m with
      | zero => simp
      | succ m => rw [beq_eq_false_iff_ne.mpr (by omega : pos + 1 ≠ 136), Bool.false_and]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [squeezeWith_bytes F st m (pos + 1) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    all_goals first
      | (simp [stateByte]; done)
      | (apply List.map_congr_left; intro j _
         simp only [Function.comp_apply, show pos + 1 + j = pos + (j + 1) by omega])

/-- **A sponge call is its block permutations.** The `n ≤ 136` bytes `spongeWith F msg dom n`
squeezes are the first `n` bytes of the state that `msg.length / 136 + 1` block permutations reach:
block `b` of the padded message xored into the rate of the previous output (the zero state before
block 0). -/
theorem spongeWith_bytes (F : KeccakState → KeccakState) (msg : List UInt8) (dom : UInt8) (n : Nat)
    (hn : n ≤ 136) :
    spongeWith F msg dom n = (List.range n).map (stateByte (blockSponge F msg dom)) := by
  unfold spongeWith
  dsimp only
  have h := absorb_eq_blocks F dom (msg.length / 136) msg {} rfl
  rw [show keccakRate - 1 = 135 from rfl, h, squeezeWith_bytes F _ n 0 (by omega)]
  simp only [Nat.zero_add]
  rfl

theorem spongeWith_32 (F : KeccakState → KeccakState) (msg : List UInt8) (dom : UInt8) :
    spongeWith F msg dom 32 = (List.range 32).map (stateByte (blockSponge F msg dom)) :=
  spongeWith_bytes F msg dom 32 (by decide)

end Dsig.Emit
