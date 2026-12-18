import PanZk.Zkvm.TransparentOpeningClimbLane

/-! # The program's sponge over whole words is `TurboSHAKE256`

`SemVmQueryPhase.spongeState m d` absorbs the words `m` in blocks of 17 words: block `c`'s words are
`m[17 c ..]`, the last block (`c = |m| / 17`) with the domain byte at word `|m| mod 17` and `0x80`
at the top of word 16; each block is xored into the first 17 lanes and the state permuted
(`Keccak-p[1600, 12]`). `stAfter` is that computation on values, block by block.

`lanes_absorbFin`: the lanes of `ValueCommitGadgets.absorbFin` (`TurboSHAKE256` in blocks) on the
words' little-endian bytes are `stAfter`'s, so `sponge_words`: the `8 dw`-byte `TurboSHAKE256` digest of
the words' bytes is `digW dw` of the first `dw` lanes of `stAfter`, for every `dw ≤ 17`.

`tri_spongeStateI`: a run of `spongeState` over the real sponge leaves those lanes in its 25 value
ids. -/

namespace PanZk.Zkvm.TransparentOpeningSponge

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentDuplex (perm)
open PanZk.Zkvm.TransparentOpeningClimb (digW digW_lanes digW_congr le64_wordBytes wordsBytes_flatMap Ids tri_thenK
  tri_constI tri_xorI tri_permI getD_mem_of)
open Dsig.Emit (KeccakState keccakP12 getLaneKs xorByteKs xorLaneKs squeezeByteList keccakRate)
open Dsig.Emit.Duplex (wordBytes wordsBytes)
open PanZk.WitnessedCall.Text (lanesOf perm_lane absorbFin turboShake_eq)
open PanZk.Zkvm.SemVmTranscript (placed placed_wordsBytes xorBytesFrom lane_xorBytesFrom getLane_xorLane)

set_option autoImplicit false

/-! ## The sponge on values -/

/-- The 25 lanes of `Keccak-p[1600, 12]` on the lanes `S`. -/
def permF (S : Nat → BitVec 64) : Nat → BitVec 64 := fun i => (perm 12 ((List.range 25).map S)).getD i 0#64

/-- Word `i` of block `c` of the sponge over `U` in `nb` blocks with domain byte `d`: the message
word, and on the last block the domain byte at word `|U| mod 17` and `0x80` at the top of word 16. -/
def blockW (U : List (BitVec 64)) (d : UInt8) (nb c i : Nat) : BitVec 64 :=
  U.getD (17 * c + i) 0#64 ^^^ (if c + 1 = nb ∧ i = U.length % 17 then BitVec.ofNat 64 d.toNat else 0#64) ^^^
    (if c + 1 = nb ∧ i = 16 then 0x8000000000000000#64 else 0#64)

/-- One block: xored into the first 17 lanes, then permuted. -/
def stepB (U : List (BitVec 64)) (d : UInt8) (nb c : Nat) (S : Nat → BitVec 64) : Nat → BitVec 64 :=
  permF fun i => if i < 17 then S i ^^^ blockW U d nb c i else S i

/-- The lanes after the first `b` blocks, from the zero state. -/
def stAfter (U : List (BitVec 64)) (d : UInt8) (nb b : Nat) : Nat → BitVec 64 :=
  (List.range b).foldl (fun S c => stepB U d nb c S) fun _ => 0#64

theorem stAfter_succ (U : List (BitVec 64)) (d : UInt8) (nb b : Nat) :
    stAfter U d nb (b + 1) = stepB U d nb b (stAfter U d nb b) := by
  simp [stAfter, List.range_succ, List.foldl_append]

theorem permF_lanes (S : Nat → BitVec 64) (X : KeccakState) (h : ∀ j < 25, S j = lanesOf X j) :
    ∀ i < 25, permF S i = lanesOf (keccakP12 X) i := by
  intro i hi
  simp only [permF, perm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]
  refine perm_lane _ X (fun j hj => ?_) i hi
  simp only [List.getElem?_range hj, Option.map_some, Option.getD_some]
  exact h j hj

theorem wordsBytes_append (A B : List UInt64) : wordsBytes (A ++ B) = wordsBytes A ++ wordsBytes B := by
  rw [wordsBytes_flatMap, wordsBytes_flatMap, wordsBytes_flatMap, List.flatMap_append]

theorem wordsBytes_take_drop (V : List UInt64) (h : 17 ≤ V.length) :
    (wordsBytes V).take 136 = wordsBytes (V.take 17) ∧ (wordsBytes V).drop 136 = wordsBytes (V.drop 17) := by
  have e : wordsBytes V = wordsBytes (V.take 17) ++ wordsBytes (V.drop 17) := by
    rw [← wordsBytes_append, List.take_append_drop]
  have hl : (wordsBytes (V.take 17)).length = 136 := by
    rw [Dsig.Emit.Duplex.wordsBytes_length, List.length_take]; omega
  rw [e]
  exact ⟨by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)],
    by rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]⟩

theorem placed0 (V : List UInt64) (j : Nat) : placed (wordsBytes V) 0 j = V.getD j 0 := by
  have := placed_wordsBytes V 0 j
  simp only [Nat.mul_zero, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero] at this
  rw [this]
  split
  · rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem getD_map_ofBitVec (U : List (BitVec 64)) (j : Nat) :
    ((U.map UInt64.ofBitVec).getD j 0).toBitVec = U.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases U[j]? <;> rfl

/-- **The sponge's lanes, block by block.** From any state `st` whose lanes are `S`, `absorbFin` on
the bytes of `U`'s words from block `b` on, with `k` full blocks left, has the lanes of blocks
`b .. b + k` of `stepB` from `S`. -/
theorem lanes_absorbFin (U : List (BitVec 64)) (d : UInt8) (nb : Nat) (hnb : nb = U.length / 17 + 1) :
    ∀ (k b : Nat) (st : KeccakState) (S : Nat → BitVec 64), (∀ j < 25, lanesOf st j = S j) →
      U.length / 17 = b + k →
      ∀ j < 25, lanesOf (absorbFin d k st (wordsBytes ((U.drop (17 * b)).map UInt64.ofBitVec))) j =
        (List.range' b (k + 1)).foldl (fun S c => stepB U d nb c S) S j
  | 0, b, st, S, hS, hk, j, hj => by
    simp only [absorbFin]
    have hV : ((U.drop (17 * b)).map UInt64.ofBitVec).length = U.length % 17 := by
      simp only [List.length_map, List.length_drop]; omega
    have hR : (wordsBytes ((U.drop (17 * b)).map UInt64.ofBitVec)).length = 8 * (U.length % 17) := by
      rw [Dsig.Emit.Duplex.wordsBytes_length, hV]
    symm
    refine permF_lanes _ _ (fun i hi => ?_) j hj
    unfold lanesOf xorByteKs
    rw [getLane_xorLane _ _ _ _ (by decide) hi, getLane_xorLane _ _ _ _ (by rw [hR]; omega) hi,
      lane_xorBytesFrom _ _ _ (by rw [hR]; omega) i hi, placed0]
    rw [hR, show 8 * (U.length % 17) / 8 = U.length % 17 by omega, show 8 * (U.length % 17) % 8 = 0 by omega,
      show (135 : Nat) / 8 = 16 from rfl, show (135 : Nat) % 8 = 7 from rfl]
    have hgV : (((U.drop (17 * b)).map UInt64.ofBitVec).getD i 0).toBitVec = U.getD (17 * b + i) 0#64 := by
      rw [getD_map_ofBitVec, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    have hc1 : (d.toUInt64 <<< ((0 : Nat) * 8).toUInt64).toBitVec = BitVec.ofNat 64 d.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp
    have hc2 : ((128 : UInt8).toUInt64 <<< ((7 : Nat) * 8).toUInt64).toBitVec = 0x8000000000000000#64 := by decide
    have hlast : b + 1 = nb := by omega
    have hst := hS i hi
    unfold lanesOf at hst
    unfold blockW
    simp only [hlast, true_and]
    by_cases h17 : i < 17
    · simp only [h17, ↓reduceIte, ← hst]
      simp only [@eq_comm _ 16 i, @eq_comm _ (U.length % 17) i]
      by_cases hp : i = U.length % 17 <;> by_cases h16 : i = 16
      · simp only [eq_true hp, eq_true h16, ↓reduceIte, UInt64.toBitVec_xor, hgV, hc1, hc2]; ac_rfl
      · simp only [eq_true hp, eq_false h16, ↓reduceIte, UInt64.toBitVec_xor, hgV, hc1, BitVec.xor_zero]; ac_rfl
      · simp only [eq_false hp, eq_true h16, ↓reduceIte, UInt64.toBitVec_xor, hgV, hc2, BitVec.xor_zero]; ac_rfl
      · simp only [eq_false hp, eq_false h16, ↓reduceIte, UInt64.toBitVec_xor, hgV, BitVec.xor_zero]
    · have hz : ((U.drop (17 * b)).map UInt64.ofBitVec).getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      simp only [h17, ↓reduceIte, show ¬ (16 = i) by omega, show ¬ (U.length % 17 = i) by omega, hz,
        UInt64.xor_zero, hst]
  | k + 1, b, st, S, hS, hk, j, hj => by
    have hV17 : 17 ≤ ((U.drop (17 * b)).map UInt64.ofBitVec).length := by
      simp only [List.length_map, List.length_drop]; omega
    obtain ⟨ht, hd⟩ := wordsBytes_take_drop _ hV17
    have hd' : ((U.drop (17 * b)).map UInt64.ofBitVec).drop 17 = (U.drop (17 * (b + 1))).map UInt64.ofBitVec := by
      rw [← List.map_drop, List.drop_drop, show 17 * b + 17 = 17 * (b + 1) by omega]
    show lanesOf (absorbFin d k (keccakP12 (xorBytesFrom
      ((wordsBytes ((U.drop (17 * b)).map UInt64.ofBitVec)).take 136) st 0))
      ((wordsBytes ((U.drop (17 * b)).map UInt64.ofBitVec)).drop 136)) j = _
    rw [ht, hd, hd', List.range'_succ, List.foldl_cons]
    refine lanes_absorbFin U d nb hnb k (b + 1) _ _ (fun i hi => ?_) (by omega) j hj
    refine (permF_lanes _ _ (fun i' hi' => ?_) i hi).symm
    have hl17 : 0 + (wordsBytes (((U.drop (17 * b)).map UInt64.ofBitVec).take 17)).length ≤ 200 := by
      rw [Dsig.Emit.Duplex.wordsBytes_length, List.length_take]; omega
    unfold lanesOf
    rw [lane_xorBytesFrom _ _ _ hl17 i' hi', placed0, UInt64.toBitVec_xor]
    have hst := hS i' hi'
    unfold lanesOf at hst
    rw [hst]
    unfold blockW
    have hnl : ¬ (b + 1 = nb) := by omega
    simp only [hnl, false_and, ↓reduceIte, BitVec.xor_zero]
    by_cases h17 : i' < 17
    · simp only [h17, ↓reduceIte]
      congr 1
      have e : (((U.drop (17 * b)).map UInt64.ofBitVec).take 17).getD i' 0 =
          ((U.drop (17 * b)).map UInt64.ofBitVec).getD i' 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left h17]
      rw [e, getD_map_ofBitVec, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    · have hz : (((U.drop (17 * b)).map UInt64.ofBitVec).take 17).getD i' 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
      simp only [h17, ↓reduceIte, hz]
      rw [show UInt64.toBitVec 0 = 0#64 from rfl, BitVec.xor_zero]

theorem lanesOf_empty : ∀ j < 25, lanesOf ({} : KeccakState) j = 0#64 := by
  intro j hj
  unfold lanesOf
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 := by omega
  all_goals rfl

/-- **The sponge over whole words.** The `8 dw`-byte `TurboSHAKE256` digest (domain `d`, `dw ≤ 17`)
of the words' little-endian bytes is the first `dw` lanes of `stAfter` after all `|U| / 17 + 1`
blocks. -/
theorem sponge_words (dw : Nat) (hdw : dw ≤ 17) (U : List (BitVec 64)) (d : UInt8) :
    Dsig.Emit.turboShake256List (wordsBytes (U.map UInt64.ofBitVec)) d (8 * dw) =
      digW dw (stAfter U d (U.length / 17 + 1) (U.length / 17 + 1)) := by
  have hR : (wordsBytes (U.map UInt64.ofBitVec)).length / 136 = U.length / 17 := by
    rw [Dsig.Emit.Duplex.wordsBytes_length, List.length_map]; omega
  rw [turboShake_eq, hR, ← digW_lanes dw hdw]
  apply digW_congr
  intro i hi
  have := lanes_absorbFin U d _ rfl (U.length / 17) 0 {} (fun _ => 0#64) lanesOf_empty (by omega) i (by omega)
  rw [Nat.mul_zero, List.drop_zero] at this
  rw [this, stAfter, List.range_eq_range']

#assert_std_axioms stAfter_succ permF_lanes wordsBytes_append wordsBytes_take_drop placed0 getD_map_ofBitVec
  lanes_absorbFin lanesOf_empty sponge_words

/-! ## The program's sponge -/

/-- The rest of a block of `spongeState` once its words `blk` are set: the 25 permutation inputs
(the block xored into the first 17 lanes of `st`, the block itself on block `0`) and the
permutation. -/
def absorbBlk (b z : Nat) (st blk : List Nat) : SP (ForInStep (List Nat)) := do
  let inp ← forIn (List.range 25) ([] : List Nat) fun i inp =>
    if i < 17 then
      if b = 0 then pure (ForInStep.yield (inp ++ [blk.getD i z]))
      else do
        let x ← SP.xor (st.getD i z) (blk.getD i z)
        pure (ForInStep.yield (inp ++ [x]))
    else pure (ForInStep.yield (inp ++ [st.getD i z]))
  let x ← SP.perm inp
  pure (ForInStep.yield x)

/-- Block `b` of `spongeState`: its words, padded on the last block. -/
def spongeBody (m : List Nat) (dom : UInt8) (z nb b : Nat) (st : List Nat) : SP (ForInStep (List Nat)) :=
  let blk := (List.range 17).map fun i => m.getD (17 * b + i) z
  if b + 1 = nb then do
    let c ← SP.const (BitVec.ofNat 64 (dom.toNat + if m.length % 17 = 16 then 128 * 2 ^ 56 else 0))
    let x ← SP.xor (blk.getD (m.length % 17) z) c
    if m.length % 17 ≠ 16 then do
      let c8 ← SP.const 9223372036854775808#64
      let y ← SP.xor ((blk.set (m.length % 17) x).getD 16 z) c8
      absorbBlk b z st ((blk.set (m.length % 17) x).set 16 y)
    else absorbBlk b z st (blk.set (m.length % 17) x)
  else absorbBlk b z st blk

theorem spongeState_eq (m : List Nat) (dom : UInt8) :
    spongeState m dom = (do
      let z ← SP.const 0#64
      let s ← forIn (List.range (m.length / 17 + 1)) (List.replicate 25 z) (spongeBody m dom z (m.length / 17 + 1))
      pure s) := rfl

theorem xor_top (x : Nat) (hx : x < 2 ^ 63) : x ^^^ 2 ^ 63 = x + 2 ^ 63 := by
  have h1 : (x ^^^ 2 ^ 63) % 2 ^ 63 = x := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero, Nat.mod_eq_of_lt hx]
  have h2 : (x ^^^ 2 ^ 63) / 2 ^ 63 = 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos 63), Nat.div_eq_of_lt hx]; rfl
  have := Nat.mod_add_div (x ^^^ 2 ^ 63) (2 ^ 63)
  rw [h1, h2] at this
  omega

/-- The padding word of a last block of 16 words: the domain byte and `0x80` in one word. -/
theorem pad16 (d : UInt8) :
    BitVec.ofNat 64 (d.toNat + 128 * 2 ^ 56) = BitVec.ofNat 64 d.toNat ^^^ 0x8000000000000000#64 := by
  have hd := d.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), xor_top _ (by omega)]

section Prog

variable (E : Env)

theorem ids_mono {I J : List Nat} {n : Nat} (h : Ids J n) (hs : ∀ x ∈ I, x ∈ J) : Ids I n := fun x hx => h x (hs x hx)

theorem ids_app {A B : List Nat} {n : Nat} : Ids (A ++ B) n ↔ Ids A n ∧ Ids B n :=
  ⟨fun h => ⟨fun x hx => h x (List.mem_append_left _ hx), fun x hx => h x (List.mem_append_right _ hx)⟩,
    fun h x hx => (List.mem_append.mp hx).elim (h.1 x) (h.2 x)⟩

theorem ids_cons {a : Nat} {B : List Nat} {n : Nat} : Ids (a :: B) n ↔ a < n ∧ Ids B n :=
  ⟨fun h => ⟨h a List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩,
    fun h x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h.1) (h.2 x)⟩

theorem ids_nil {n : Nat} : Ids [] n ↔ True := ⟨fun _ => trivial, fun _ _ hx => absurd hx List.not_mem_nil⟩

/-- Close `Ids L n` from `Ids L' n` when `L`'s pieces are among `L'`'s. -/
macro "idstac " h:ident : tactic =>
  `(tactic| (simp only [ids_app, ids_cons, ids_nil, List.append_assoc, and_true] at $h ⊢; simp only [$h:term, and_self, and_true, true_and]))

/-- The permutation's input lane `i` of a block: the block word xored into lane `i < 17` of `st`
(the block word alone on block `0`), lane `i` of `st` above. -/
def inpVal (b z : Nat) (st blk : List Nat) (i : Nat) : BitVec 64 :=
  if i < 17 then (if b = 0 then E.w (blk.getD i z) else E.w (st.getD i z) ^^^ E.w (blk.getD i z)) else E.w (st.getD i z)

theorem permF_congr (S S' : Nat → BitVec 64) (h : ∀ i < 25, S i = S' i) : permF S = permF S' := by
  unfold permF
  rw [List.map_congr_left fun i hi => h i (List.mem_range.mp hi)]

/-- **A block's permutation**: `absorbBlk` leaves in its 25 value ids `Keccak-p[1600, 12]` of the
block's inputs (`inpVal`). -/
theorem tri_absorbBlk (hE : E.sponge = PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) (I : List Nat)
    (b z : Nat) (st blk : List Nat) (hz : z ∈ I) (hst : ∀ x ∈ st, x ∈ I) (hblk : ∀ x ∈ blk, x ∈ I) :
    Tri E (fun n _ => Ids I n) (absorbBlk b z st blk) (fun r n _ => ∃ st', r = .yield st' ∧ Ids (st' ++ I) n ∧
      st'.length = 25 ∧ ∀ i < 25, E.w (st'.getD i 0) = permF (inpVal E b z st blk) i) := by
  unfold absorbBlk
  let J : Nat → List Nat → Nat → Nat → Prop := fun t inp n _ =>
    Ids (inp ++ I) n ∧ (inp.length = t ∧ ∀ t' < t, E.w (inp.getD t' 0) = inpVal E b z st blk t')
  have hsI : ∀ i, st.getD i z ∈ I := fun i => getD_mem_of hz hst
  have hbI : ∀ i, blk.getD i z ∈ I := fun i => getD_mem_of hz hblk
  have snoc : ∀ (inp : List Nat) (x : Nat) (n : Nat), Ids (x :: (inp ++ I)) n → Ids ((inp ++ [x]) ++ I) n :=
    fun inp x n h => ids_mono h fun y hy => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
      rcases hy with (hy | rfl) | hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hy)
  have ext : ∀ (inp : List Nat) (t x : Nat), inp.length = t → (∀ t' < t, E.w (inp.getD t' 0) = inpVal E b z st blk t') →
      E.w x = inpVal E b z st blk t → (inp ++ [x]).length = t + 1 ∧
        ∀ t' < t + 1, E.w ((inp ++ [x]).getD t' 0) = inpVal E b z st blk t' := fun inp t x hl hv hx => by
    refine ⟨by simp [hl], fun t' ht' => ?_⟩
    by_cases h : t' < t
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      exact hv t' h
    · rw [show t' = t by omega, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl,
        Nat.sub_self]
      exact hx
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range 25) _ J (fun t ht inp => ?_) [])
    (fun n _ h => ⟨by simpa using h, rfl, fun t' h => absurd h (Nat.not_lt_zero _)⟩) fun inp n e h => h) fun inp => ?_
  · simp only [List.getElem_range]
    refine tri_ite E _ (fun h17 => tri_ite E _ (fun hb0 => ?_) fun hb0 => ?_) fun h17 => ?_
    · exact tri_ret E _ fun n e ⟨hI, hl, hv⟩ => ⟨_, rfl, snoc inp _ n (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hI _ (List.mem_append_right _ (hbI t))
        · exact hI y hy), ext inp t _ hl hv (by simp [inpVal, h17, hb0])⟩
    · refine tri_bind E (tri_frame E (tri_xorI E (inp ++ I) (st.getD t z) (blk.getD t z)
        (List.mem_append_right _ (hsI t)) (List.mem_append_right _ (hbI t)))
        (fun _ _ => inp.length = t ∧ ∀ t' < t, E.w (inp.getD t' 0) = inpVal E b z st blk t')
        fun _ _ _ _ _ _ h => h) fun x => ?_
      exact tri_ret E _ fun n e ⟨⟨hI, hx⟩, hl, hv⟩ => ⟨_, rfl, snoc inp x n hI,
        ext inp t x hl hv (by simp [inpVal, h17, hb0, hx])⟩
    · exact tri_ret E _ fun n e ⟨hI, hl, hv⟩ => ⟨_, rfl, snoc inp _ n (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hI _ (List.mem_append_right _ (hsI t))
        · exact hI y hy), ext inp t _ hl hv (by simp [inpVal, h17])⟩
  · simp only [List.length_range]
    refine tri_bind E (tri_conseq E (tri_frame E (tri_permI E (inp ++ I) inp fun x hx => List.mem_append_left _ hx)
      (fun _ _ => inp.length = 25 ∧ ∀ t' < 25, E.w (inp.getD t' 0) = inpVal E b z st blk t')
      fun _ _ _ _ _ _ h => h) (fun n e h => ⟨h.1, h.2⟩) fun os n e h => h) fun os => ?_
    refine tri_ret E _ fun n e ⟨⟨hI, hlen, r', hsp, hw⟩, hl, hv⟩ => ⟨os, rfl, ids_mono hI fun y hy => by
      simp only [List.mem_append] at hy ⊢
      rcases hy with hy | hy
      · exact Or.inl hy
      · exact Or.inr (Or.inr hy), hlen, fun i hi => ?_⟩
    rw [hE] at hsp
    have hpl : (inp.map E.w).length = 25 := by simp [hl]
    have hperm := (PanZk.Zkvm.TransparentDuplex.permStep_real 12 0x1F _ _ hpl).mp ⟨r', hsp, rfl⟩
    have hin : inp.map E.w = (List.range 25).map (inpVal E b z st blk) := by
      apply List.ext_getElem (by simp [hl])
      intro t h1 h2
      simp only [List.length_map] at h1
      have := hv t (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
      simp [this]
    rw [hw i hi]
    unfold permF
    rw [← hin, ← hperm]
    simp [List.getD_eq_getElem?_getD, hi]

theorem getD_set_ne {l : List Nat} {p i d x : Nat} (h : i ≠ p) : (l.set p x).getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem getD_set_eq {l : List Nat} {p d x : Nat} (h : p < l.length) : (l.set p x).getD p d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

theorem mem_set_of {l I : List Nat} {p x : Nat} (hl : ∀ y ∈ l, y ∈ I) (hx : x ∈ I) : ∀ y ∈ l.set p x, y ∈ I :=
  fun y hy => (List.mem_or_eq_of_mem_set hy).elim (hl y) fun h => h ▸ hx

theorem w_getD (m : List Nat) (z j : Nat) (hz : E.w z = 0#64) : E.w (m.getD j z) = (m.map E.w).getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases m[j]? <;> simp [hz]

/-- **The program's sponge**: over the real sponge, `spongeState m d` leaves in its 25 value ids the
lanes `stAfter` of the words of `m` after all `|m| / 17 + 1` blocks. -/
theorem tri_spongeStateI (hE : E.sponge = PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) (I m : List Nat)
    (d : UInt8) (hm : ∀ x ∈ m, x ∈ I) :
    Tri E (fun n _ => Ids I n) (spongeState m d) (fun st n _ => Ids (st ++ I) n ∧ st.length = 25 ∧
      ∀ i < 25, E.w (st.getD i 0) = stAfter (m.map E.w) d (m.length / 17 + 1) (m.length / 17 + 1) i) := by
  rw [spongeState_eq]
  refine tri_thenK E (tri_constI E I 0#64) fun z => ?_
  generalize hnb : m.length / 17 + 1 = nb
  let U := m.map E.w
  have hUl : U.length = m.length := by simp [U]
  let J : Nat → List Nat → Nat → Nat → Prop := fun t st n _ =>
    Ids (st ++ z :: I) n ∧ (st.length = 25 ∧ (E.w z = 0#64 → ∀ i < 25, E.w (st.getD i z) = stAfter U d nb t i))
  have hzI : ∀ I' : List Nat, z ∈ I' ++ z :: I := fun I' => List.mem_append_right _ List.mem_cons_self
  have hmI : ∀ I' : List Nat, ∀ x ∈ m, x ∈ I' ++ z :: I := fun I' x hx =>
    List.mem_append_right _ (List.mem_cons_of_mem _ (hm x hx))
  refine tri_conseq E (tri_forIn E (List.range nb) _ J (fun t ht st => ?_) (List.replicate 25 z))
    (fun n _ h => ⟨fun x hx => ?_, by simp, fun hz i hi => ?_⟩) fun st n e ⟨hI, hl, hv⟩ hz =>
      ⟨ids_mono hI fun y hy => ?_, hl, fun i hi => ?_⟩
  rotate_left
  · rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]; exact h _ List.mem_cons_self
    · exact h x hx
  · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hi]; exact hz
  · rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_left _ hy
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
  · rw [List.length_range] at hv
    have := hv hz i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this ⊢
    exact this
  -- one block
  simp only [List.getElem_range]
  let F : Prop := st.length = 25 ∧ (E.w z = 0#64 → ∀ i < 25, E.w (st.getD i z) = stAfter U d nb t i)
  let G : Nat → BitVec 64 := fun i =>
    if i < 17 then (if t = 0 then 0#64 else E.w (st.getD i z)) ^^^ blockW U d nb t i else E.w (st.getD i z)
  have hstep : ∀ st' : List Nat, F → (E.w z = 0#64 → ∀ i < 25, E.w (st'.getD i 0) = permF G i) → st'.length = 25 →
      E.w z = 0#64 → ∀ i < 25, E.w (st'.getD i z) = stAfter U d nb (t + 1) i := fun st' ⟨_, hF⟩ hP hl hz i hi => by
    rw [stAfter_succ, stepB, ← permF_congr G _ fun i' hi' => ?_]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have := hP hz i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
      exact this
    · simp only [G]
      by_cases h17 : i' < 17
      · simp only [h17, ↓reduceIte]
        by_cases ht0 : t = 0
        · subst ht0; simp [stAfter]
        · simp only [ht0, ↓reduceIte, hF hz i' hi']
      · simp only [h17, ↓reduceIte, hF hz i' hi']
  -- the block's spec, from `absorbBlk`
  have hblk : ∀ (blk : List Nat) (L : List Nat), (∀ x ∈ blk, x ∈ L ++ st ++ z :: I) →
      Tri E (fun n _ => Ids (L ++ st ++ z :: I) n) (absorbBlk t z st blk) (fun r n _ => ∃ st', r = .yield st' ∧
        Ids (st' ++ st ++ z :: I) n ∧ st'.length = 25 ∧
        ((∀ i < 17, E.w (blk.getD i z) = blockW U d nb t i) → ∀ i < 25, E.w (st'.getD i 0) = permF G i)) :=
    fun blk L hbI => tri_conseq E (tri_absorbBlk E hE (L ++ st ++ z :: I) t z st blk
      (List.mem_append_right _ List.mem_cons_self) (fun x hx => List.mem_append_left _ (List.mem_append_right _ hx))
      hbI) (fun n e h => h) fun r n e ⟨st', hr, hI, hl, hv⟩ => ⟨st', hr, by idstac hI, hl, fun hbv i hi => by
          rw [hv i hi]
          apply congrFun (permF_congr _ _ fun i' hi' => ?_) i
          simp only [inpVal, G]
          by_cases h17 : i' < 17
          · simp only [h17, ↓reduceIte, hbv i' h17]
            by_cases ht0 : t = 0 <;> simp [ht0]
          · simp only [h17, ↓reduceIte]⟩
  have body : Tri E (fun n _ => Ids (st ++ z :: I) n) (spongeBody m d z nb t st) (fun r n _ => ∃ st', r = .yield st' ∧
      Ids (st' ++ st ++ z :: I) n ∧ st'.length = 25 ∧ (E.w z = 0#64 → ∀ i < 25, E.w (st'.getD i 0) = permF G i)) := by
    have hmz : ∀ i, m.getD (17 * t + i) z ∈ z :: I := fun i =>
      getD_mem_of List.mem_cons_self fun x hx => List.mem_cons_of_mem _ (hm x hx)
    have hblkI : ∀ x ∈ (List.range 17).map (fun i => m.getD (17 * t + i) z), x ∈ z :: I := fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact hmz i
    have hval : E.w z = 0#64 → ∀ i < 17, E.w (((List.range 17).map fun i => m.getD (17 * t + i) z).getD i z) =
        U.getD (17 * t + i) 0#64 := fun hz i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some,
        w_getD E m z _ hz]
    unfold spongeBody
    dsimp only
    refine tri_ite E _ (fun hlast => ?_) fun hlast => ?_
    · refine tri_thenK E (tri_constI E _ _) fun c => ?_
      refine tri_thenK E (tri_xorI E _ _ c
        (List.mem_cons_of_mem _ (List.mem_append_right _ (getD_mem_of List.mem_cons_self hblkI)))
        List.mem_cons_self) fun x => ?_
      have hpw : m.length % 17 < ((List.range 17).map fun i => m.getD (17 * t + i) z).length := by simp; omega
      have hbl : (((List.range 17).map fun i => m.getD (17 * t + i) z).set (m.length % 17) x).length = 17 := by simp
      have hU : U.length % 17 = m.length % 17 := by rw [hUl]
      refine tri_ite E _ (fun h16 => ?_) fun h16 => ?_
      · refine tri_thenK E (tri_constI E _ _) fun c8 => ?_
        refine tri_thenK E (tri_xorI E _ _ c8 (List.mem_cons_of_mem _ (getD_mem_of
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
          (mem_set_of (fun y hy => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hblkI y hy))))
            List.mem_cons_self))) List.mem_cons_self) fun y => ?_
        refine tri_conseq E (hblk _ [y, c8, x, c] (mem_set_of (mem_set_of (fun w hw => List.mem_append_right _
          (hblkI w hw)) (by simp)) (by simp))) (fun n e h => by idstac h)
          fun r n e ⟨st', hr, hI, hl, hv⟩ hy hc8 hx hc => ⟨st', hr, hI, hl, fun hz => hv fun i hi => ?_⟩
        unfold blockW
        simp only [hlast, true_and, hU]
        by_cases hi16 : i = 16
        · subst hi16
          rw [getD_set_eq (by rw [hbl]; omega), hy, getD_set_ne (Ne.symm h16), hval hz 16 (by omega), hc8]
          simp only [show ¬ (16 = m.length % 17) from fun h => h16 h.symm, ↓reduceIte, BitVec.xor_zero]
        · rw [getD_set_ne hi16]
          by_cases hip : i = m.length % 17
          · subst hip
            rw [getD_set_eq hpw, hx, hc, hval hz _ hi]
            simp [h16]
          · rw [getD_set_ne hip, hval hz i hi]
            simp [hip, hi16]
      · have h16' : m.length % 17 = 16 := Classical.byContradiction h16
        refine tri_conseq E (hblk _ [x, c] (mem_set_of (fun w hw => List.mem_append_right _
          (hblkI w hw)) (by simp))) (fun n e h => by idstac h)
          fun r n e ⟨st', hr, hI, hl, hv⟩ hx hc => ⟨st', hr, hI, hl, fun hz => hv fun i hi => ?_⟩
        unfold blockW
        simp only [hlast, true_and, hU]
        by_cases hip : i = m.length % 17
        · subst hip
          rw [getD_set_eq hpw, hx, hc, hval hz _ hi]
          simp only [h16', ↓reduceIte, pad16, BitVec.xor_assoc]
        · rw [getD_set_ne hip, hval hz i hi]
          simp [hip, show i ≠ 16 by omega]
    · refine tri_conseq E (hblk _ [] (fun x hx => List.mem_append_right _ (hblkI x hx))) (fun n e h => h)
        fun r n e ⟨st', hr, hI, hl, hv⟩ => ⟨st', hr, hI, hl, fun hz => hv fun i hi => ?_⟩
      rw [hval hz i hi]
      unfold blockW
      simp [hlast]
  exact tri_conseq E (tri_frame E body (fun _ _ => F) fun _ _ _ _ _ _ h => h) (fun n e h => h)
    fun r n e ⟨⟨st', hr, hI, hl, hv⟩, hF⟩ => ⟨st', hr, by idstac hI, hl, hstep st' hF hv hl⟩

#assert_std_axioms xor_top pad16 ids_mono ids_app ids_cons ids_nil permF_congr tri_absorbBlk getD_set_ne getD_set_eq
  mem_set_of w_getD tri_spongeStateI spongeState_eq

end Prog

end PanZk.Zkvm.TransparentOpeningSponge
