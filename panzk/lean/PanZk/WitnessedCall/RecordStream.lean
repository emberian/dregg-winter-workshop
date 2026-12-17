import PanZk.WitnessedCall.RecordPoly

/-! # `PanZk.WitnessedCall.RecordStream` — the record regions' word operations, byte by byte

The record regions (`rec_start`, `chunk`, `rec_end` of `RecordBook`) carry 51 words and compute
their stream checks with word operations on byte masks. This module gives

* the bridge from a carried region's operations to `RegionSatisfiesContract`: the region's inputs
  as a trie (`carryTrie`) that `sop_bvcgen` reads position by position, and
  `regionSatisfiesContract_of_carried`;
* the words `shlVar`, `shrVarInv` and `lowBytesClamp` compute, op for op in the form
  `sop_bvcgen` leaves (`shlVarW`, `shrVarInvW`, `lowBytesClampW`), and what they are: shifts by
  whole bytes and the mask of the bytes `b` of a word with `y + b < a`;
* `checkWord` (`checkWordW`) byte by byte: a passing word's content bytes are in the stream
  (`checkWordW_streamByte`), its padding bytes are zero (`checkWordW_padByte`), and the words it
  returns are the type byte in place (`checkWordW_tb`) and the mask of the bytes inside the
  ciphertext (`checkWordW_ltCt`). -/

namespace PanZk.WitnessedCall.RecordBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmRefine (maskOf SRec)
open PanZk.Zkvm.WordCompile (ShiftOp)

set_option autoImplicit false

/-! ## 1. Carried regions -/

/-- The trie of the values `g 0 .. g (n - 1)` (`ValEnv.get`'s layout, `d` levels): position `i`
has a node exactly when `i < n`, as a trie written by `ValEnv.set` at `0, 1, .., n - 1` has. -/
def heapOf (g : Nat → BitVec 64) (n : Nat) : Nat → ValEnv
  | 0 => .empty
  | d + 1 => if 0 < n then
      .node (g 0) (heapOf (fun m => g (2 * m + 1)) (n / 2) d) (heapOf (fun m => g (2 * m + 2)) ((n - 1) / 2) d)
    else .empty

theorem heapOf_get : ∀ (d : Nat) (g : Nat → BitVec 64) (n j : Nat),
    (heapOf g n d).get j = if j < n ∧ j < 2 ^ d - 1 then g j else 0#64
  | 0, _, _, _ => by simp [heapOf, ValEnv.get_empty]
  | d + 1, g, n, 0 => by
    have : 1 < 2 ^ (d + 1) := Nat.one_lt_two_pow (by omega)
    rw [heapOf]
    split
    · rw [ValEnv.get_node_zero]
      have hc : 0 < n ∧ 0 < 2 ^ (d + 1) - 1 := ⟨by omega, by omega⟩
      simp [hc]
    · rw [ValEnv.get_empty, ite_eq_right_iff.mpr (fun h => absurd h.1 (by omega))]
  | d + 1, g, n, i + 1 => by
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [heapOf]
    split
    · by_cases hi : i % 2 = 0
      · have e : i = 2 * (i / 2) := by omega
        rw [e, ValEnv.get_node_left _ _ _ _ _ (heapOf_get d _ _ (i / 2)), hp]
        split <;> split <;> first | rfl | omega
      · have e : i + 1 = 2 * (i / 2) + 2 := by omega
        rw [e, ValEnv.get_node_right _ _ _ _ _ (heapOf_get d _ _ (i / 2)), hp]
        split <;> split <;> first | rfl | omega
    · rw [ValEnv.get_empty, ite_eq_right_iff.mpr (fun h => absurd h.1 (by omega))]

/-- A record region's inputs: `a0`, `a1`, then the carried word `k` as `x k`. -/
def carryVal (a0 a1 : BitVec 64) (x : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => a0
  | 1 => a1
  | k + 2 => x k

/-- The trie of a record region's inputs (51 carried words). -/
def carryTrie (a0 a1 : BitVec 64) (x : Nat → BitVec 64) : ValEnv := heapOf (carryVal a0 a1 x) 53 6

theorem carryTrie_get (a0 a1 : BitVec 64) (x : Nat → BitVec 64) (j : Nat) :
    (carryTrie a0 a1 x).get j = ([a0, a1] ++ (List.range 51).map x).getD j 0#64 := by
  rw [carryTrie, heapOf_get]
  split
  · match j with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk : k < 51 := by omega
      simp [carryVal, List.getD_eq_getElem?_getD, hk]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

theorem opsBWPEnv_congr {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {ops : List SOp} {t t' : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    (h : ∀ j, t.get j = t'.get j) (hk : OpsBWPEnv mem sponge CallOk ops t n fuel Post) :
    OpsBWPEnv mem sponge CallOk ops t' n fuel Post :=
  fun es hl hE hF hS hL => hk es hl (fun j => (h j).trans (hE j)) hF hS hL

/-- A region with 51 carried words satisfies its contract when its operations establish it from
`carryTrie`, for every function `x` giving the carried words. -/
theorem regionSatisfiesContract_of_carried (book : SemBook) (sponge : SpongeRel)
    (Contracts : BookContracts book) (src : SemSrc) (hAll : src.ops.all SOp.noField = true)
    (hn : src.ncarry = 51)
    (hwp : ∀ (mem : Heap) (a0 a1 fuelIn : BitVec 64) (x : Nat → BitVec 64),
      OpsBWP mem sponge (ContractCallOk Contracts mem) src.ops (carryTrie a0 a1 x)
        53 (fuelIn - BitVec.ofNat 64 src.cost)
        (fun tF _ => Contracts src.regionId mem a0 a1 ((List.range 51).map x) (tF.get src.ret))) :
    RegionSatisfiesContract book sponge Contracts src := by
  apply regionSatisfiesContract_of_opsBWP book sponge Contracts src (List.all_eq_true.mp hAll)
  intro mem a0 a1 fuelIn cs hcs
  rw [hn] at hcs
  have hx : (List.range 51).map (fun i => cs.getD i 0#64) = cs := by
    apply List.ext_getElem (by simp [hcs])
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  have := hwp mem a0 a1 fuelIn (fun i => cs.getD i 0#64) hAll
  rw [hx] at this
  rw [hcs]
  refine opsBWPEnv_congr (fun j => ?_) this
  rw [carryTrie_get, hx, envMatches_ofList]

/-- A region's source when it holds no slot values. -/
def plainSrcC (regionId : Nat) (name : String) (cost ncarry : Nat) (prog : SP Nat) : SemSrc :=
  let r := prog.run { nvals := 2 + ncarry, nexts := 0, ops := [] }
  { regionId := regionId, name := name, cost := cost, ops := r.2.ops.reverse, ret := r.1,
    slotBase := 0, ncarry := ncarry }

/-- `SP.regionC` differs from `plainSrcC` at most in its slot base, which no contract reads. -/
theorem regionSatisfiesContract_regionC (book : SemBook) (sponge : SpongeRel)
    (Contracts : BookContracts book) (regionId : Nat) (name : String) (cost ncarry : Nat) (prog : SP Nat)
    (h : RegionSatisfiesContract book sponge Contracts (plainSrcC regionId name cost ncarry prog)) :
    RegionSatisfiesContract book sponge Contracts (SP.regionC regionId name cost ncarry prog) := by
  unfold SP.regionC
  dsimp only
  split
  · exact h
  · exact h

/-! ## 2. Masks, muxes and byte shifts -/

theorem muxVal64_maskOf (b : Bool) (x y : BitVec 64) : muxVal64 (maskOf b) x y = if b then x else y := by
  cases b <;> rfl

theorem sll_eval (x : BitVec 64) (k : UInt8) (hk : k.toNat < 64) : (ShiftOp.sll k).eval x = x <<< k.toNat := by
  simp [ShiftOp.eval, Nat.not_le.mpr hk]

theorem srl_eval (x : BitVec 64) (k : UInt8) (hk : k.toNat < 64) : (ShiftOp.srl k).eval x = x >>> k.toNat := by
  simp [ShiftOp.eval, Nat.not_le.mpr hk]

/-- `shlVar x (s0, s1, s2)` as its operations compute it. -/
def shlVarW (x s0 s1 s2 : BitVec 64) : BitVec 64 :=
  let y1 := muxVal64 s0 ((ShiftOp.sll 8).eval x) x
  let y2 := muxVal64 s1 ((ShiftOp.sll 16).eval y1) y1
  muxVal64 s2 ((ShiftOp.sll 32).eval y2) y2

/-- `shrVarInv x (s0, s1, s2)` as its operations compute it. -/
def shrVarInvW (x s0 s1 s2 : BitVec 64) : BitVec 64 :=
  let y1 := muxVal64 s0 x ((ShiftOp.srl 8).eval x)
  let y2 := muxVal64 s1 y1 ((ShiftOp.srl 16).eval y1)
  muxVal64 s2 y2 ((ShiftOp.srl 32).eval y2)

/-- The masks of the three bits of `s`. -/
abbrev bitMasks (s : Nat) : BitVec 64 × BitVec 64 × BitVec 64 :=
  (maskOf (s.testBit 0), maskOf (s.testBit 1), maskOf (s.testBit 2))

theorem ushiftRight_ushiftRight' (x : BitVec 64) (a b : Nat) : x >>> a >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_ushiftRight, Nat.add_assoc]

/-- **`shlVar` shifts left by `s` bytes**, `s < 8` given by the masks of its bits. -/
theorem shlVarW_eq (x : BitVec 64) (s : Nat) (hs : s < 8) :
    shlVarW x (bitMasks s).1 (bitMasks s).2.1 (bitMasks s).2.2 = x <<< (8 * s) := by
  match s, hs with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp (config := { decide := true }) only [shlVarW, muxVal64_maskOf, ShiftOp.eval]
    simp [← BitVec.shiftLeft_add]

/-- **`shrVarInv` shifts right by `7 - s` bytes**, `s < 8` given by the masks of its bits. -/
theorem shrVarInvW_eq (x : BitVec 64) (s : Nat) (hs : s < 8) :
    shrVarInvW x (bitMasks s).1 (bitMasks s).2.1 (bitMasks s).2.2 = x >>> (8 * (7 - s)) := by
  match s, hs with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp (config := { decide := true }) only [shrVarInvW, muxVal64_maskOf, ShiftOp.eval]
    simp [ushiftRight_ushiftRight']

/-- `lowBytesClamp a y` as its operations compute it. -/
def lowBytesClampW (a y : BitVec 64) : BitVec 64 :=
  let t := a - y
  let sh := shlVarW (BitVec.allOnes 64) (maskOf (t.getLsbD 0)) (maskOf (((ShiftOp.srl 1).eval t).getLsbD 0))
    (maskOf (((ShiftOp.srl 2).eval t).getLsbD 0))
  muxVal64 (ltuMask64 a (y + 8#64)) (muxVal64 (ltuMask64 y a) (~~~sh) 0#64) (BitVec.allOnes 64)

theorem getLsbD_srl (t : BitVec 64) (k : UInt8) (hk : k.toNat < 64) :
    ((ShiftOp.srl k).eval t).getLsbD 0 = t.toNat.testBit k.toNat := by
  rw [srl_eval _ _ hk, BitVec.getLsbD_ushiftRight, BitVec.getLsbD, Nat.add_zero]

/-- **`lowBytesClamp a y` is the mask of the bytes `b` with `y + b < a`.** -/
theorem lowBytesClampW_getLsbD (a y : BitVec 64) (hy : y.toNat + 8 < 2 ^ 64) (i : Nat) (hi : i < 64) :
    (lowBytesClampW a y).getLsbD i = decide (y.toNat + i / 8 < a.toNat) := by
  have hy8 : (y + 8#64).toNat = y.toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  unfold lowBytesClampW
  simp only [ltuMask64, muxVal64_maskOf, hy8]
  by_cases h1 : a.toNat < y.toNat + 8
  · by_cases h2 : y.toNat < a.toNat
    · have ht : (a - y).toNat = a.toNat - y.toNat := by rw [BitVec.toNat_sub]; omega
      have hb : ∀ j, (a - y).getLsbD j = (a.toNat - y.toNat).testBit j := fun j => by
        rw [BitVec.getLsbD, ht]
      rw [getLsbD_srl _ _ (by decide), getLsbD_srl _ _ (by decide), hb 0, ht]
      have hk : a.toNat - y.toNat < 8 := by omega
      have := shlVarW_eq (BitVec.allOnes 64) (a.toNat - y.toNat) hk
      simp only [show (1 : UInt8).toNat = 1 from rfl, show (2 : UInt8).toNat = 2 from rfl, this,
        decide_eq_true h1, decide_eq_true h2, ↓reduceIte, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
      have hd : i / 8 < a.toNat - y.toNat ↔ i < 8 * (a.toNat - y.toNat) := by omega
      cases h3 : decide (i < 8 * (a.toNat - y.toNat)) <;>
        cases h4 : decide (y.toNat + i / 8 < a.toNat) <;> simp_all <;> omega
    · simp only [decide_eq_true h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte,
        BitVec.getLsbD_zero]
      exact (decide_eq_false (by omega)).symm
  · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_allOnes, hi]
    exact (decide_eq_true (by omega)).symm

/-! ## 3. Bytes of words -/

open PanZk.WitnessedCall.Text (streamByte streamBytes byteOf byteOf_lt)

theorem testBit_byteOf (w : BitVec 64) (k j : Nat) (hj : j < 8) :
    (byteOf w k).testBit j = w.getLsbD (8 * k + j) := by
  rw [byteOf, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    BitVec.getLsbD, decide_eq_true hj, Bool.true_and, Nat.add_comm]

theorem byteOf_eq_of_bits (w w' : BitVec 64) (k k' : Nat)
    (h : ∀ j < 8, w.getLsbD (8 * k + j) = w'.getLsbD (8 * k' + j)) : byteOf w k = byteOf w' k' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · rw [testBit_byteOf _ _ _ hj, testBit_byteOf _ _ _ hj, h j hj]
  · have hp : (256 : Nat) ≤ 2 ^ j :=
      (show (256 : Nat) = 2 ^ 8 from rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (byteOf_lt w k) hp),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (byteOf_lt w' k') hp)]

theorem byteOf_zero_of_bits (w : BitVec 64) (k : Nat) (h : ∀ j < 8, w.getLsbD (8 * k + j) = false) :
    byteOf w k = 0 := by
  have := byteOf_eq_of_bits w 0#64 k 0 (fun j hj => by rw [h j hj, BitVec.getLsbD_zero])
  rw [this]; rfl

/-- Byte `b` of stream word `kw` is stream byte `8 kw + b`. -/
theorem streamByte_word (mem : Heap) (base : BitVec 64) (kw b : Nat) (hb : b < 8) :
    streamByte mem base (8 * kw + b) =
      byteOf (if kw % 2 = 1 then (mem (base + BitVec.ofNat 64 (kw / 2))).2
        else (mem (base + BitVec.ofNat 64 (kw / 2))).1) b := by
  unfold streamByte
  have h1 : (8 * kw + b) / 16 = kw / 2 := by omega
  have h2 : (8 * kw + b) % 8 = b := by omega
  rw [h1, h2]
  dsimp only
  by_cases hk : kw % 2 = 1
  · have h3 : ¬ (8 * kw + b) % 16 < 8 := by omega
    simp only [h3, hk, ↓reduceIte]
  · have h3 : (8 * kw + b) % 16 < 8 := by omega
    simp only [h3, hk, ↓reduceIte]

/-! ## 4. `checkWord` -/

/-- `checkWord` as its operations compute it, on the plaintext word `pt`, the previous one `prev`,
the record byte `y` and the state's words: the bits of `pos mod 8` (`s0 s1 s2`), `ls = L + pos mod 8`,
`lowM`, `on`, `k0`, `base`, `l1 = L + 1`, the ciphertext length `ct` and `L`. -/
def checkWordW (mem : Heap) (pt prev y s0 s1 s2 ls lowM on k0 base l1 ct l : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 :=
  let e := shlVarW pt s0 s1 s2 ^^^ shrVarInvW ((ShiftOp.srl 8).eval prev) s0 s1 s2
  let m := (lowBytesClampW ls y &&& muxVal64 (isZeroMask64 y) lowM (BitVec.allOnes 64)) &&& on
  let kw := k0 + (ShiftOp.srl 3).eval y
  let cell := base + (ShiftOp.srl 1).eval kw
  let rd := neZeroMask64 m
  let w := muxVal64 (maskOf (kw.getLsbD 0)) (if rd.getLsbD 0 = true then (mem cell).2 else 0#64)
    (if rd.getLsbD 0 = true then (mem cell).1 else 0#64)
  let gtL := lowBytesClampW l1 y
  let ltCt := lowBytesClampW ct y
  let atL := lowBytesClampW l y
  ((w ^^^ e) &&& m ||| pt &&& (~~~gtL &&& ltCt), pt &&& (gtL &&& ~~~atL), ltCt)

theorem getLsbD_maskOf (b : Bool) (i : Nat) (hi : i < 64) : (maskOf b).getLsbD i = b := by
  cases b
  · simp [maskOf]
  · show (BitVec.allOnes 64).getLsbD i = true
    rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hi

theorem getLsbD_muxVal64 (m x y : BitVec 64) (i : Nat) :
    (muxVal64 m x y).getLsbD i = if m.getLsbD 0 then x.getLsbD i else y.getLsbD i := by
  unfold muxVal64; split <;> simp_all

/-- The stream word `checkWord` compares, bit by bit: the plaintext word shifted up by `s` bytes,
the previous one's top `s` bytes below it. -/
theorem shiftedWord_getLsbD (pt prev : BitVec 64) (s : Nat) (hs : s < 8) (i : Nat) (hi : i < 64) :
    (shlVarW pt (bitMasks s).1 (bitMasks s).2.1 (bitMasks s).2.2 ^^^
        shrVarInvW ((ShiftOp.srl 8).eval prev) (bitMasks s).1 (bitMasks s).2.1 (bitMasks s).2.2).getLsbD i =
      if s ≤ i / 8 then pt.getLsbD (i - 8 * s) else prev.getLsbD (i + 64 - 8 * s) := by
  rw [shlVarW_eq _ _ hs, shrVarInvW_eq _ _ hs, srl_eval _ _ (by decide)]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true,
    Bool.true_and, show (8 : UInt8).toNat = 8 from rfl, ← Nat.add_assoc]
  by_cases h : s ≤ i / 8
  · have h1 : ¬ i < 8 * s := by omega
    have h2 : 64 ≤ 8 + 8 * (7 - s) + i := by omega
    simp [h, h1, BitVec.getLsbD_of_ge prev _ h2]
  · have h1 : i < 8 * s := by omega
    have h2 : 8 + 8 * (7 - s) + i = i + 64 - 8 * s := by omega
    simp [h, h1, h2]

section CheckWord

variable (mem : Heap) (pt prev y s0 s1 s2 ls lowM on k0 base l1 ct l : BitVec 64) (s L n : Nat)

/-- The third word `checkWord` returns is the mask of the bytes inside the ciphertext. -/
theorem checkWordW_ltCt (hct : ct.toNat = n) (hy : y.toNat + 8 < 2 ^ 64) (i : Nat) (hi : i < 64) :
    (checkWordW mem pt prev y s0 s1 s2 ls lowM on k0 base l1 ct l).2.2.getLsbD i =
      decide (y.toNat + i / 8 < n) := by
  simp only [checkWordW]
  rw [lowBytesClampW_getLsbD _ _ hy i hi, hct]

/-- The second word `checkWord` returns is the plaintext word's byte at record byte `L`, in place. -/
theorem checkWordW_tb (hl1 : l1.toNat = L + 1) (hl : l.toNat = L) (hy : y.toNat + 8 < 2 ^ 64)
    (i : Nat) (hi : i < 64) :
    (checkWordW mem pt prev y s0 s1 s2 ls lowM on k0 base l1 ct l).2.1.getLsbD i =
      (pt.getLsbD i && decide (y.toNat + i / 8 = L)) := by
  simp only [checkWordW, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  rw [lowBytesClampW_getLsbD l1 y hy i hi, lowBytesClampW_getLsbD l y hy i hi, hl1, hl]
  have e : (decide (y.toNat + i / 8 < L + 1) && !decide (y.toNat + i / 8 < L)) = decide (y.toNat + i / 8 = L) := by
    by_cases h1 : y.toNat + i / 8 < L <;> by_cases h2 : y.toNat + i / 8 = L <;> simp [h1, h2] <;> omega
  rw [e]

/-- **A word `checkWord` passes has zero padding**: its bytes after record byte `L` and inside the
ciphertext are zero. -/
theorem checkWordW_pad (hl1 : l1.toNat = L + 1) (hct : ct.toNat = n) (hy : y.toNat + 8 < 2 ^ 64)
    (hbad : (checkWordW mem pt prev y s0 s1 s2 ls lowM on k0 base l1 ct l).1 = 0#64)
    (i : Nat) (hi : i < 64) (h1 : L + 1 ≤ y.toNat + i / 8) (h2 : y.toNat + i / 8 < n) :
    pt.getLsbD i = false := by
  have hb := congrArg (·.getLsbD i) hbad
  simp only [checkWordW, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
  rw [lowBytesClampW_getLsbD ct y hy i hi, hct] at hb
  rw [lowBytesClampW_getLsbD l1 y hy i hi, hl1] at hb
  have e1 : decide (y.toNat + i / 8 < L + 1) = false := decide_eq_false (by omega)
  have e2 : decide (y.toNat + i / 8 < n) = true := decide_eq_true h2
  simpa [e1, e2] using hb.2

/-- **A word `checkWord` passes is in the stream**: for application data (`on` set), every byte
`b` of stream word `k0 + y / 8` that holds a content byte (record byte `y + b - s` with `s` the
stream offset `pos mod 8`, at least `0` and below `L`) is that byte of the shifted plaintext. -/
theorem checkWordW_stream (hs : s < 8) (hs0 : s0 = (bitMasks s).1) (hs1 : s1 = (bitMasks s).2.1)
    (hs2 : s2 = (bitMasks s).2.2) (hls : ls.toNat = L + s) (hlowM : lowM = BitVec.allOnes 64 <<< (8 * s))
    (hon : on = maskOf true) (hy : y.toNat + 8 < 2 ^ 64) (hy8 : y.toNat % 8 = 0)
    (hkw : k0.toNat + y.toNat / 8 < 2 ^ 64)
    (hbad : (checkWordW mem pt prev y s0 s1 s2 ls lowM on k0 base l1 ct l).1 = 0#64)
    (i : Nat) (hi : i < 64) (h1 : y.toNat + i / 8 < L + s) (h2 : y.toNat ≠ 0 ∨ s ≤ i / 8) :
    (if (k0.toNat + y.toNat / 8) % 2 = 1 then (mem (base + BitVec.ofNat 64 ((k0.toNat + y.toNat / 8) / 2))).2
      else (mem (base + BitVec.ofNat 64 ((k0.toNat + y.toNat / 8) / 2))).1).getLsbD i =
      if s ≤ i / 8 then pt.getLsbD (i - 8 * s) else prev.getLsbD (i + 64 - 8 * s) := by
  subst hlowM hon
  have hb := congrArg (·.getLsbD i) hbad
  simp only [checkWordW, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
    Bool.or_eq_false_iff] at hb
  have hm : ((lowBytesClampW ls y &&& muxVal64 (isZeroMask64 y) (BitVec.allOnes 64 <<< (8 * s))
      (BitVec.allOnes 64)) &&& maskOf true).getLsbD i = true := by
    simp only [BitVec.getLsbD_and, getLsbD_maskOf _ _ hi, getLsbD_muxVal64, isZeroMask64,
      maskOf_bit0, lowBytesClampW_getLsbD _ _ hy i hi, hls, decide_eq_true h1, Bool.true_and, Bool.and_true,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hi]
    by_cases hy0 : y = 0#64
    · have : s ≤ i / 8 := by
        rcases h2 with h2 | h2
        · exact absurd (by rw [hy0]; rfl) h2
        · exact h2
      simp [hy0, decide_true]
      try omega
    · simp [hy0]
  have hmne : ((lowBytesClampW ls y &&& muxVal64 (isZeroMask64 y) (BitVec.allOnes 64 <<< (8 * s))
      (BitVec.allOnes 64)) &&& maskOf true) ≠ 0#64 := by
    intro h0; rw [h0, BitVec.getLsbD_zero] at hm; exact Bool.false_ne_true hm
  have hkwv : (k0 + (ShiftOp.srl 3).eval y).toNat = k0.toNat + y.toNat / 8 := by
    rw [srl_eval _ _ (by decide), BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [show (3 : UInt8).toNat = 3 from rfl]
    omega
  have hcell : base + (ShiftOp.srl 1).eval (k0 + (ShiftOp.srl 3).eval y) =
      base + BitVec.ofNat 64 ((k0.toNat + y.toNat / 8) / 2) := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [srl_eval _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hkwv,
      BitVec.toNat_ofNat]
    simp only [show (1 : UInt8).toNat = 1 from rfl]
    omega
  have hodd : (k0 + (ShiftOp.srl 3).eval y).getLsbD 0 = decide ((k0.toNat + y.toNat / 8) % 2 = 1) := by
    rw [BitVec.getLsbD, hkwv, Nat.testBit_zero]
  have hm2 := hm
  simp only [BitVec.getLsbD_and, getLsbD_muxVal64, isZeroMask64, maskOf_bit0] at hm2
  simp only [neZeroMask64, maskOf_bit0, decide_eq_true hmne, ↓reduceIte, getLsbD_muxVal64, isZeroMask64,
    hm2, Bool.and_true, hcell, hodd] at hb
  have hE := shiftedWord_getLsbD pt prev s hs i hi
  rw [← hs0, ← hs1, ← hs2] at hE
  rw [← hE, BitVec.getLsbD_xor]
  have hx := hb.1
  generalize (shlVarW pt s0 s1 s2).getLsbD i = a at hx ⊢
  generalize (shrVarInvW ((ShiftOp.srl 8).eval prev) s0 s1 s2).getLsbD i = c at hx ⊢
  by_cases hk : (k0.toNat + y.toNat / 8) % 2 = 1
  · simp only [hk, decide_true, ↓reduceIte] at hx ⊢
    generalize (mem (base + BitVec.ofNat 64 ((k0.toNat + y.toNat / 8) / 2))).2.getLsbD i = w at hx ⊢
    revert hx; cases w <;> cases a <;> cases c <;> decide
  · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    generalize (mem (base + BitVec.ofNat 64 ((k0.toNat + y.toNat / 8) / 2))).1.getLsbD i = w at hx ⊢
    revert hx; cases w <;> cases a <;> cases c <;> decide

/-- `checkWordW_stream` byte by byte: stream byte `8 (k0 + y / 8) + b` is plaintext byte `b - s` of
`pt`, or for `b < s` byte `8 - s + b` of `prev`. -/
theorem checkWordW_streamByte (hs : s < 8) (hs0 : s0 = (bitMasks s).1) (hs1 : s1 = (bitMasks s).2.1)
    (hs2 : s2 = (bitMasks s).2.2) (hls : ls.toNat = L + s) (hlowM : lowM = BitVec.allOnes 64 <<< (8 * s))
    (hon : on = maskOf true) (hy : y.toNat + 8 < 2 ^ 64) (hy8 : y.toNat % 8 = 0)
    (hkw : k0.toNat + y.toNat / 8 < 2 ^ 64)
    (hbad : (checkWordW mem pt prev y s0 s1 s2 ls lowM on k0 base l1 ct l).1 = 0#64)
    (b : Nat) (hb : b < 8) (h1 : y.toNat + b < L + s) (h2 : y.toNat ≠ 0 ∨ s ≤ b) :
    streamByte mem base (8 * (k0.toNat + y.toNat / 8) + b) =
      if s ≤ b then byteOf pt (b - s) else byteOf prev (8 - s + b) := by
  rw [streamByte_word _ _ _ _ hb]
  have key := fun j (hj : j < 8) => checkWordW_stream mem pt prev y s0 s1 s2 ls lowM on k0 base l1 ct l s L
    hs hs0 hs1 hs2 hls hlowM hon hy hy8 hkw hbad (8 * b + j) (by omega) (by omega) (by omega)
  have hd : ∀ j, j < 8 → (8 * b + j) / 8 = b := fun j hj => by omega
  generalize (if (k0.toNat + y.toNat / 8) % 2 = 1 then (mem (base + BitVec.ofNat 64 ((k0.toNat + y.toNat / 8) / 2))).2
    else (mem (base + BitVec.ofNat 64 ((k0.toNat + y.toNat / 8) / 2))).1) = W at key ⊢
  by_cases hsb : s ≤ b
  · rw [if_pos hsb]
    apply byteOf_eq_of_bits
    intro j hj
    rw [key j hj, hd j hj, if_pos hsb]
    congr 1; omega
  · rw [if_neg hsb]
    apply byteOf_eq_of_bits
    intro j hj
    rw [key j hj, hd j hj, if_neg hsb]
    congr 1; omega

/-- `checkWordW_pad` byte by byte. -/
theorem checkWordW_padByte (hl1 : l1.toNat = L + 1) (hct : ct.toNat = n) (hy : y.toNat + 8 < 2 ^ 64)
    (hbad : (checkWordW mem pt prev y s0 s1 s2 ls lowM on k0 base l1 ct l).1 = 0#64)
    (b : Nat) (hb : b < 8) (h1 : L + 1 ≤ y.toNat + b) (h2 : y.toNat + b < n) : byteOf pt b = 0 :=
  byteOf_zero_of_bits _ _ fun j hj =>
    checkWordW_pad mem pt prev y s0 s1 s2 ls lowM on k0 base l1 ct l L n hl1 hct hy hbad (8 * b + j)
      (by omega) (by omega) (by omega)

end CheckWord

end PanZk.WitnessedCall.RecordBook

#assert_std_axioms
  PanZk.WitnessedCall.RecordBook.regionSatisfiesContract_of_carried
  PanZk.WitnessedCall.RecordBook.regionSatisfiesContract_regionC
  PanZk.WitnessedCall.RecordBook.lowBytesClampW_getLsbD
  PanZk.WitnessedCall.RecordBook.checkWordW_streamByte
  PanZk.WitnessedCall.RecordBook.checkWordW_padByte
  PanZk.WitnessedCall.RecordBook.checkWordW_tb
  PanZk.WitnessedCall.RecordBook.checkWordW_ltCt
