import Dsig.Emit.MlDsa.Spec
import Dsig.Emit.MlDsa.Bits
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-! # ML-DSA-65: bytes and decoded signatures

`verifyInternal` decodes `pk` and `sigma` and runs `verifyDecoded`; this module states that as an
equivalence (`verifyInternal_eq_true_iff`) and goes back the other way: `sigEncode` is FIPS 204
Algorithm 26 (`sigEncode`, with Algorithm 20 `HintBitPack`), and every decoded signature that
`verifyDecoded` accepts has an encoding that `verifyInternal` and `verify` accept
(`verifyInternal_sigEncode`, `verify_sigEncode`).

`verifyDecoded` reads `z` and `h` only on the box `s < lCols`, `r < kRows`, `j < 256`
(`verifyDecoded_congr`). On that box the decoded `z` of the encoding is `z` (it lies in
`(-(gamma1 - beta), gamma1 - beta)`, so `gamma1 - z` fits 20 bits) and the unpacked hint is `h`
(it has at most `omega` ones, so the packing passes every check of `HintBitUnpack`).
-/
namespace Dsig.Emit.MlDsa

set_option autoImplicit false

/-! ## Encoding (Algorithms 20 and 26) -/

/-- Bit `n` of the packed response: bit `n % 20` of `gamma1 - z s j`, coefficient `n / 20 =
    256 s + j`. -/
def zPackBit (z : Nat → Nat → Int) (n : Nat) : Bool :=
  (((gamma1 : Nat) : Int) - z (n / 20 / 256) (n / 20 % 256)).toNat.testBit (n % 20)

/-- `len` bytes holding the bits `f 0, f 1, …`, least significant bit first. -/
def packBytes (f : Nat → Bool) (len : Nat) : List UInt8 :=
  (List.range len).map fun i => UInt8.ofNat (natOfBits (fun b => f (8 * i + b)) 8)

/-- The columns of the ones of row `r`, increasing. -/
def hintRow (h : Nat → Nat → Bool) (r : Nat) : List Nat := (List.range 256).filter (h r)

/-- The columns of the ones of rows `0 .. n - 1`, row by row. -/
def hintRows (h : Nat → Nat → Bool) (n : Nat) : List Nat := (List.range n).flatMap (hintRow h)

/-- Algorithm 20 `HintBitPack`: the columns of the ones in bytes `0 .. omega - 1` (zeros after
    them), then at byte `omega + r` the number of ones in rows `0 .. r`. -/
def hintBitPack (h : Nat → Nat → Bool) : List UInt8 :=
  (List.range omega).map (fun p => UInt8.ofNat ((hintRows h kRows).getD p 0)) ++
    (List.range kRows).map fun r => UInt8.ofNat (hintRows h (r + 1)).length

/-- Algorithm 26 `sigEncode`: `c_tilde`, the 20-bit packing of `gamma1 - z`, `HintBitPack(h)`. -/
def sigEncode (ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool) : List UInt8 :=
  ctilde ++ packBytes (zPackBit z) (lCols * 640) ++ hintBitPack h

/-- `t1` as `pkDecode` (Algorithm 23) reads it from `pk`. -/
def pkT1 (pk : List UInt8) : Nat → Nat → Nat :=
  fun r j => readBits pk.toArray (8 * 32 + 10 * (256 * r + j)) 10

/-- `mu = H(H(pk, 64) || M', 64)` (Algorithm 8 steps 6 and 7). -/
def muOf (pk mPrime : List UInt8) : List UInt8 := shake256 (shake256 pk 64 ++ mPrime) 64

theorem sigEncode_length (ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (hc : ctilde.length = 48) : (sigEncode ctilde z h).length = 3309 := by
  simp [sigEncode, packBytes, hintBitPack, hc, lCols, omega, kRows]

/-! ## Sums, bits and lists -/

namespace ByteBridge


theorem sumRange_succ (n : Nat) (f : Nat → Nat) : sumRange (n + 1) f = sumRange n f + f n := by
  simp [sumRange, List.range_succ, List.foldl_append]

theorem sumRange_congr (n : Nat) (f g : Nat → Nat) (H : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun i hi => H i (by omega)), H n (by omega)]

theorem sumRange_testBit (v : Nat) : ∀ w,
    sumRange w (fun k => (if v.testBit k then 1 else 0) <<< k) = v % 2 ^ w
  | 0 => by simp [sumRange, Nat.mod_one]
  | w + 1 => by
    rw [sumRange_succ, sumRange_testBit v w, Nat.mod_pow_succ, Nat.shiftLeft_eq,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ w) with hb | hb <;> simp [hb]

theorem shiftRight_mod_two (x b : Nat) : x >>> b % 2 = if x.testBit b then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have := Nat.mod_lt (x / 2 ^ b) (by decide : 2 > 0)
  by_cases hb : x / 2 ^ b % 2 = 1
  · simp [hb]
  · simp [hb]; omega

theorem byte_shiftRight_mod_two (g : Nat → Bool) (b : Nat) (hb : b < 8) :
    (UInt8.ofNat (natOfBits g 8)).toNat >>> b % 2 = if g b then 1 else 0 := by
  rw [UInt8.toNat_ofNat_of_lt' (natOfBits_lt g 8), shiftRight_mod_two, natOfBits_testBit]
  simp [hb]

theorem toArray_getD (l : List UInt8) (i : Nat) : l.toArray.getD i 0 = l.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem getD_append_left (l l' : List UInt8) (i : Nat) (hi : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_right (l l' : List UInt8) (i : Nat) :
    (l ++ l').getD (l.length + i) 0 = l'.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_append_right_of_le (l l' : List UInt8) (i : Nat) (hi : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem extract_getD (l : List UInt8) (a b p : Nat) (hp : a + p < b) (hb : b ≤ l.length) :
    (l.toArray.extract a b).getD p 0 = l.getD (a + p) 0 := by
  have hsz : p < (l.toArray.extract a b).size := by
    rw [Array.size_extract, List.size_toArray]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some,
    Array.getElem_extract, List.getElem_toArray, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem packBytes_getD (f : Nat → Bool) (len i : Nat) (hi : i < len) :
    (packBytes f len).getD i 0 = UInt8.ofNat (natOfBits (fun b => f (8 * i + b)) 8) := by
  simp [packBytes, List.getD_eq_getElem?_getD, hi]

theorem rangeMap_congr {α : Type} (n : Nat) (f g : Nat → α) (H : ∀ i, i < n → f i = g i) :
    (Array.range n).map f = (Array.range n).map g := by
  apply Array.ext
  · simp
  · intro i h1 _
    simp only [Array.getElem_map, Array.getElem_range]
    exact H i (by simpa using h1)

theorem tab_congr (f g : Nat → Nat) (H : ∀ j, j < 256 → f j = g j) : tab f = tab g :=
  rangeMap_congr 256 f g H

theorem filter_range_length (p : Nat → Bool) (n : Nat) :
    ((List.range n).filter p).length = sumRange n (fun j => if p j then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, sumRange_succ]
    cases hp : p n <;> simp [List.filter, hp]

theorem getD_nat_append_right (l l' : List Nat) (i : Nat) :
    (l ++ l').getD (l.length + i) 0 = l'.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_nat_append_left (l l' : List Nat) (i : Nat) (hi : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_nat_lt (l : List Nat) (i : Nat) (H : ∀ x, x ∈ l → x < 256) : l.getD i 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases hl : l[i]? with
  | none => simp
  | some x => exact H x (List.mem_of_getElem? hl)

theorem range_map_getD (l : List Nat) : (List.range l.length).map (fun n => l.getD n 0) = l := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

end ByteBridge

open ByteBridge

/-! ## `verifyDecoded` reads `z` and `h` on the box -/

theorem zNormOk_congr (z z' : Nat → Nat → Int)
    (hz : ∀ s j, s < lCols → j < 256 → z s j = z' s j) : zNormOk z = zNormOk z' := by
  apply Bool.eq_iff_iff.2
  simp only [zNormOk, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro H s hs j hj; rw [← hz s j hs hj]; exact H s hs j hj
  · intro H s hs j hj; rw [hz s j hs hj]; exact H s hs j hj

theorem hintWeight_congr (h h' : Nat → Nat → Bool)
    (hh : ∀ r j, r < kRows → j < 256 → h r j = h' r j) : hintWeight h = hintWeight h' := by
  unfold hintWeight
  exact sumRange_congr _ _ _ fun r hr =>
    sumRange_congr _ _ _ fun j hj => by rw [hh r j hr hj]

theorem wApprox_congr (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (c : Poly)
    (z z' : Nat → Nat → Int) (hz : ∀ s j, s < lCols → j < 256 → z s j = z' s j) (r : Nat) :
    wApprox aHat t1 c z r = wApprox aHat t1 c z' r := by
  have e : (Array.range lCols).map (fun s => ntt (tab fun j => zModQ (z s j))) =
      (Array.range lCols).map (fun s => ntt (tab fun j => zModQ (z' s j))) :=
    rangeMap_congr _ _ _ fun s hs => by
      rw [tab_congr _ _ fun j hj => by rw [hz s j hs hj]]
  simp only [wApprox, e]

theorem w1Of_congr (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (c : Poly)
    (z z' : Nat → Nat → Int) (h h' : Nat → Nat → Bool)
    (hz : ∀ s j, s < lCols → j < 256 → z s j = z' s j)
    (hh : ∀ r j, r < kRows → j < 256 → h r j = h' r j) :
    w1Of aHat t1 c z h = w1Of aHat t1 c z' h' := by
  unfold w1Of
  exact rangeMap_congr _ _ _ fun r hr => by
    simp only [wApprox_congr aHat t1 c z z' hz r]
    exact tab_congr _ _ fun j hj => by rw [hh r j hr hj]

/-- `verifyDecoded` reads `z s j` only for `s < lCols`, `j < 256` and `h r j` only for
    `r < kRows`, `j < 256`. -/
theorem verifyDecoded_congr (blocks : Nat) (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat)
    (mu ctilde : List UInt8) (z z' : Nat → Nat → Int) (h h' : Nat → Nat → Bool)
    (hz : ∀ s j, s < lCols → j < 256 → z s j = z' s j)
    (hh : ∀ r j, r < kRows → j < 256 → h r j = h' r j) :
    verifyDecoded blocks aHat t1 mu ctilde z h = verifyDecoded blocks aHat t1 mu ctilde z' h' := by
  unfold verifyDecoded
  cases sampleInBall blocks ctilde with
  | none => rfl
  | some c =>
    simp only [zNormOk_congr z z' hz, hintWeight_congr h h' hh, w1Of_congr aHat t1 c z z' h h' hz hh]

/-- What an accepted decoded signature satisfies besides the hash check. -/
theorem verifyDecoded_facts (blocks : Nat) (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat)
    (mu ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (hv : verifyDecoded blocks aHat t1 mu ctilde z h = true) :
    zNormOk z = true ∧ hintWeight h ≤ omega ∧ ctilde.length = ctildeBytes := by
  unfold verifyDecoded at hv
  split at hv
  · exact absurd hv (by decide)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2.1⟩

/-! ## The response round trip -/

theorem zNormOk_bounds (z : Nat → Nat → Int) (hz : zNormOk z = true) (s j : Nat)
    (hs : s < lCols) (hj : j < 256) :
    -((gamma1 - beta : Nat) : Int) < z s j ∧ z s j < ((gamma1 - beta : Nat) : Int) := by
  simp only [zNormOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hz
  exact hz s hs j hj

/-- Bit `20 c + k` of the packing, read where `readBits` reads it. -/
theorem sigEncode_bit (ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (hc : ctilde.length = 48) (n : Nat) (hn : n < 25600) :
    ((sigEncode ctilde z h).toArray.getD ((8 * 48 + n) / 8) 0).toNat >>> ((8 * 48 + n) % 8) % 2 =
      if zPackBit z n then 1 else 0 := by
  have e1 : (8 * 48 + n) / 8 = ctilde.length + n / 8 := by omega
  have e2 : (8 * 48 + n) % 8 = n % 8 := by omega
  have hlt : n / 8 < (packBytes (zPackBit z) (lCols * 640)).length := by
    simp [packBytes, lCols]; omega
  rw [e1, e2, toArray_getD, sigEncode, List.append_assoc, getD_append_right,
    getD_append_left _ _ _ hlt, packBytes_getD _ _ _ (by simp [lCols]; omega),
    byte_shiftRight_mod_two _ _ (Nat.mod_lt _ (by decide))]
  have e3 : 8 * (n / 8) + n % 8 = n := by omega
  rw [e3]

/-- The decoder recovers `z` on the box. -/
theorem sigEncode_z (ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (hc : ctilde.length = 48) (hz : zNormOk z = true) (s j : Nat) (hs : s < lCols) (hj : j < 256) :
    ((gamma1 : Nat) : Int) -
        (readBits (sigEncode ctilde z h).toArray (8 * 48 + 20 * (256 * s + j)) 20 : Nat) = z s j := by
  have hb := zNormOk_bounds z hz s j hs hj
  have hs' : s < 5 := hs
  let v := (((gamma1 : Nat) : Int) - z s j).toNat
  have hv : v < 2 ^ 20 := by
    simp only [v, gamma1, beta] at hb ⊢; omega
  have hr : readBits (sigEncode ctilde z h).toArray (8 * 48 + 20 * (256 * s + j)) 20 = v := by
    unfold readBits
    rw [sumRange_congr 20 _ (fun k => (if v.testBit k then 1 else 0) <<< k), sumRange_testBit,
      Nat.mod_eq_of_lt hv]
    intro k hk
    rw [Nat.add_assoc, sigEncode_bit ctilde z h hc _ (by omega)]
    have q1 : (20 * (256 * s + j) + k) / 20 = 256 * s + j := by omega
    have q2 : (256 * s + j) / 256 = s := by omega
    have q3 : (256 * s + j) % 256 = j := by omega
    have q4 : (20 * (256 * s + j) + k) % 20 = k := by omega
    simp only [zPackBit, q1, q2, q3, q4, v]
  rw [hr]
  simp only [v, gamma1, beta] at hb ⊢
  omega

/-! ## The hint round trip -/

theorem hintRows_succ (h : Nat → Nat → Bool) (n : Nat) :
    hintRows h (n + 1) = hintRows h n ++ hintRow h n := by
  simp [hintRows, List.range_succ, List.flatMap_append]

theorem hintRows_length (h : Nat → Nat → Bool) (n : Nat) :
    (hintRows h n).length = sumRange n fun r => (hintRow h r).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hintRows_succ, List.length_append, ih, sumRange_succ]

theorem hintWeight_eq (h : Nat → Nat → Bool) : hintWeight h = (hintRows h kRows).length := by
  rw [hintRows_length, hintWeight]
  exact sumRange_congr _ _ _ fun r _ => (filter_range_length (h r) 256).symm

theorem hintRows_prefix (h : Nat → Nat → Bool) (a : Nat) :
    ∀ b, a ≤ b → ∃ t, hintRows h b = hintRows h a ++ t := by
  intro b hab
  induction b with
  | zero => exact ⟨[], by rw [Nat.le_zero.1 hab]; simp⟩
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le hab with hlt | heq
    · obtain ⟨t, ht⟩ := ih (by omega)
      exact ⟨t ++ hintRow h b, by rw [hintRows_succ, ht, List.append_assoc]⟩
    · exact ⟨[], by rw [heq]; simp⟩

theorem hintRow_lt (h : Nat → Nat → Bool) (r x : Nat) (hx : x ∈ hintRow h r) : x < 256 := by
  simp only [hintRow, List.mem_filter, List.mem_range] at hx
  exact hx.1

theorem hintRows_lt (h : Nat → Nat → Bool) (n x : Nat) (hx : x ∈ hintRows h n) : x < 256 := by
  simp only [hintRows, List.mem_flatMap] at hx
  obtain ⟨r, _, hr⟩ := hx
  exact hintRow_lt h r x hr

/-- One row of `HintBitUnpack` (the step of its fold). -/
def unpackStep (y : Array UInt8) (st : Option (Nat × List (Nat × Nat))) (i : Nat) :
    Option (Nat × List (Nat × Nat)) :=
  st.bind fun (index, ones) =>
    let stop := (y.getD (omega + i) 0).toNat
    if stop < index ∨ stop > omega then none
    else
      let idx := (List.range (stop - index)).map fun n => (y.getD (index + n) 0).toNat
      if (List.range (idx.length - 1)).all fun n => idx.getD n 0 < idx.getD (n + 1) 0 then
        some (stop, ones ++ idx.map fun j => (i, j))
      else none

theorem hintBitUnpack_eq (y : Array UInt8) :
    hintBitUnpack y = ((List.range kRows).foldl (unpackStep y) (some (0, []))).bind
      fun (index, ones) =>
        if (List.range (omega - index)).all fun n => y.getD (index + n) 0 == 0 then
          some fun r j => ones.contains (r, j)
        else none := rfl

/-- The ones of rows `0 .. n - 1` as `(row, column)` pairs. -/
def hintOnes (h : Nat → Nat → Bool) (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun r => (hintRow h r).map fun j => (r, j)

theorem hintOnes_succ (h : Nat → Nat → Bool) (n : Nat) :
    hintOnes h (n + 1) = hintOnes h n ++ (hintRow h n).map fun j => (n, j) := by
  simp [hintOnes, List.range_succ, List.flatMap_append]

theorem hintRow_increasing (h : Nat → Nat → Bool) (r : Nat) :
    ((List.range ((hintRow h r).length - 1)).all fun n =>
      (hintRow h r).getD n 0 < (hintRow h r).getD (n + 1) 0) = true := by
  have hp : List.Pairwise (· < ·) (hintRow h r) := List.pairwise_lt_range.filter _
  rw [List.pairwise_iff_getElem] at hp
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro n hn
  have h1 : n < (hintRow h r).length := by omega
  have h2 : n + 1 < (hintRow h r).length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some]
  exact hp n (n + 1) h1 h2 (by omega)

/-- `HintBitUnpack` of bytes that agree with `HintBitPack(h)` returns a hint equal to `h` on the
    box, when `h` has at most `omega` ones. -/
theorem hintBitUnpack_pack (h : Nat → Nat → Bool) (hw : hintWeight h ≤ omega) (y : Array UInt8)
    (hy : ∀ p, p < omega + kRows → y.getD p 0 = (hintBitPack h).getD p 0) :
    ∃ h', hintBitUnpack y = some h' ∧ ∀ r j, r < kRows → j < 256 → h' r j = h r j := by
  rw [hintWeight_eq] at hw
  have hall : ∀ x, x ∈ hintRows h kRows → x < 256 := hintRows_lt h kRows
  have hlenLe : ∀ n, n ≤ kRows → (hintRows h n).length ≤ omega := fun n hn => by
    obtain ⟨t, ht⟩ := hintRows_prefix h n kRows hn
    have := congrArg List.length ht
    simp only [List.length_append] at this
    omega
  -- the bytes `0 .. omega - 1`
  have hlo : ∀ p, p < omega → (y.getD p 0).toNat = (hintRows h kRows).getD p 0 := fun p hp => by
    rw [hy p (by simp [omega, kRows] at hp ⊢; omega), hintBitPack,
      getD_append_left _ _ _ (by simpa using hp)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp,
      Option.map_some, Option.getD_some]
    rw [← List.getD_eq_getElem?_getD]
    exact UInt8.toNat_ofNat_of_lt' (getD_nat_lt _ _ hall)
  -- the bytes `omega .. omega + kRows - 1`
  have hhi : ∀ r, r < kRows → (y.getD (omega + r) 0).toNat = (hintRows h (r + 1)).length :=
    fun r hr => by
      have hlen : ((List.range omega).map
          (fun p => UInt8.ofNat ((hintRows h kRows).getD p 0))).length = omega := by simp
      rw [hy (omega + r) (by omega), hintBitPack, getD_append_right_of_le _ _ _ (by rw [hlen]; omega), hlen,
        Nat.add_sub_cancel_left]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
        Option.map_some, Option.getD_some]
      exact UInt8.toNat_ofNat_of_lt' (by have := hlenLe (r + 1) hr; simp only [omega, UInt8.size] at this ⊢; omega)
  -- the fold
  have hfold : ∀ n, n ≤ kRows → (List.range n).foldl (unpackStep y) (some (0, [])) =
      some ((hintRows h n).length, hintOnes h n) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hstop := hhi n (by omega)
      rw [hintRows_succ, List.length_append] at hstop
      have hle := hlenLe (n + 1) hn
      rw [hintRows_succ, List.length_append] at hle
      obtain ⟨t, ht⟩ := hintRows_prefix h (n + 1) kRows hn
      rw [hintRows_succ, List.append_assoc] at ht
      have hidx : ((List.range ((hintRows h n).length + (hintRow h n).length -
            (hintRows h n).length)).map fun k => (y.getD ((hintRows h n).length + k) 0).toNat) =
          hintRow h n := by
        rw [Nat.add_sub_cancel_left]
        conv => rhs; rw [← range_map_getD (hintRow h n)]
        apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        rw [hlo _ (by omega), ht, getD_nat_append_right, getD_nat_append_left _ _ _ hk]
      simp only [unpackStep, Option.bind_some, hstop]
      rw [ite_eq_right (by omega), hidx, ite_eq_left (hintRow_increasing h n), hintRows_succ,
        List.length_append, hintOnes_succ]
  rw [hintBitUnpack_eq, hfold kRows (Nat.le_refl _), Option.bind_some]
  have htrail : ((List.range (omega - (hintRows h kRows).length)).all fun n =>
      y.getD ((hintRows h kRows).length + n) 0 == 0) = true := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    intro k hk
    have e := hlo ((hintRows h kRows).length + k) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at e
    exact UInt8.toNat_inj.1 e
  dsimp only
  rw [ite_eq_left htrail]
  refine ⟨_, rfl, fun r j hr hj => ?_⟩
  apply Bool.eq_iff_iff.2
  simp only [List.contains_iff_mem, hintOnes, List.mem_flatMap, List.mem_range, List.mem_map,
    Prod.mk.injEq, hintRow, List.mem_filter]
  constructor
  · rintro ⟨r', _, j', ⟨_, hj'⟩, rfl, rfl⟩
    exact hj'
  · intro hrj
    exact ⟨r, hr, j, ⟨hj, hrj⟩, rfl, rfl⟩

/-! ## The bridge -/

/-- `verifyInternal` is `verifyDecoded` on the decoded inputs. -/
theorem verifyInternal_eq_true_iff (blocks : Nat) (pk mPrime sig : List UInt8) :
    verifyInternal blocks pk mPrime sig = true ↔
      pk.length = 1952 ∧ sig.length = 3309 ∧
      ∃ aHat h, expandA (pk.take 32) = some aHat ∧
        hintBitUnpack (sig.toArray.extract (48 + lCols * 640) 3309) = some h ∧
        verifyDecoded blocks aHat (pkT1 pk) (muOf pk mPrime) (sig.take 48)
          (fun s j => ((gamma1 : Nat) : Int) - (readBits sig.toArray (8 * 48 + 20 * (256 * s + j)) 20 : Nat)) h = true := by
  unfold verifyInternal
  by_cases hl : pk.length ≠ 1952 ∨ sig.length ≠ 3309
  · rw [ite_eq_left hl]
    constructor
    · intro e; exact absurd e (by decide)
    · rintro ⟨h1, h2, _⟩; omega
  · rw [ite_eq_right hl]
    have h1 : pk.length = 1952 := by omega
    have h2 : sig.length = 3309 := by omega
    cases hE : expandA (pk.take 32) with
    | none => simp
    | some aHat =>
      cases hH : hintBitUnpack (sig.toArray.extract (48 + lCols * 640) 3309) with
      | none => simp only [hH]; simp
      | some hh => simp only [hH]; simp [h1, h2, muOf]; rfl

/-- Every decoded signature `verifyDecoded` accepts has a byte encoding `verifyInternal` accepts. -/
theorem verifyInternal_sigEncode (blocks : Nat) (pk mPrime : List UInt8)
    (aHat : Nat → Nat → Nat → Nat) (ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (hpk : pk.length = 1952) (hA : expandA (pk.take 32) = some aHat)
    (hv : verifyDecoded blocks aHat (pkT1 pk) (muOf pk mPrime) ctilde z h = true) :
    verifyInternal blocks pk mPrime (sigEncode ctilde z h) = true := by
  obtain ⟨hz, hw, hc⟩ := verifyDecoded_facts _ _ _ _ _ _ _ hv
  have hc' : ctilde.length = 48 := hc
  have hlen := sigEncode_length ctilde z h hc'
  have hzl : (packBytes (zPackBit z) (lCols * 640)).length = 3200 := by simp [packBytes, lCols]
  obtain ⟨h', hu, hh'⟩ := hintBitUnpack_pack h hw
    ((sigEncode ctilde z h).toArray.extract (48 + lCols * 640) 3309) (fun p hp => by
      have hp' : p < 61 := by simpa [omega, kRows] using hp
      rw [extract_getD _ _ _ _ (by simp only [lCols]; omega) (Nat.le_of_eq hlen.symm)]
      have e : 48 + lCols * 640 + p = (ctilde ++ packBytes (zPackBit z) (lCols * 640)).length + p := by
        rw [List.length_append, hc', hzl]; simp only [lCols]
      rw [e, sigEncode, getD_append_right])
  refine (verifyInternal_eq_true_iff _ _ _ _).2 ⟨hpk, hlen, aHat, h', hA, hu, ?_⟩
  have htake : (sigEncode ctilde z h).take 48 = ctilde := by
    rw [sigEncode, List.append_assoc]; exact List.take_left' hc'
  rw [htake, verifyDecoded_congr blocks aHat (pkT1 pk) (muOf pk mPrime) ctilde _ z h' h
    (fun s j hs hj => sigEncode_z ctilde z h hc' hz s j hs hj) hh']
  exact hv

theorem verify_sigEncode (blocks : Nat) (pk msg ctx : List UInt8)
    (aHat : Nat → Nat → Nat → Nat) (ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (hctx : ctx.length ≤ 255) (hpk : pk.length = 1952) (hA : expandA (pk.take 32) = some aHat)
    (hv : verifyDecoded blocks aHat (pkT1 pk)
      (muOf pk ([0, UInt8.ofNat ctx.length] ++ ctx ++ msg)) ctilde z h = true) :
    verify blocks pk msg ctx (sigEncode ctilde z h) = true := by
  simp only [verify, decide_eq_true hctx, Bool.true_and]
  exact verifyInternal_sigEncode blocks pk _ aHat ctilde z h hpk hA hv

/-! ## Concrete checks -/

/-- Ones at `(0, 3)`, `(0, 200)` and `(2, 7)`. -/
def hint3 (r j : Nat) : Bool := (r == 0 && (j == 3 || j == 200)) || (r == 2 && j == 7)

/-- The packing of Algorithm 20: the columns, zeros, then the running counts `2, 2, 3, 3, 3, 3`. -/
#tooth tooth_hintBitPack_hint3 :
    hintBitPack hint3 = [3, 200, 7] ++ List.replicate 52 0 ++ [2, 2, 3, 3, 3, 3] := by
  decide +kernel

#tooth tooth_hintBitUnpack_hint3 :
    (hintBitUnpack (hintBitPack hint3).toArray).map (fun f => (f 0 3, f 0 200, f 2 7, f 1 7, f 2 3)) =
      some (true, true, true, false, false) := by
  decide +kernel

/-- Without `hintWeight h ≤ omega` the packing does not decode: the all-ones hint is refused. -/
#tooth tooth_overweight_hint_refused :
    (hintBitUnpack (hintBitPack fun _ _ => true).toArray).isNone = true := by
  decide +kernel

/-- One coefficient of the response read back from a whole encoded signature. -/
#tooth tooth_sigEncode_z_coefficient :
    ((gamma1 : Nat) : Int) - (readBits (sigEncode (List.replicate 48 7) (fun s j => (s : Int) * 1000 - j) hint3).toArray
      (8 * 48 + 20 * (256 * 3 + 5)) 20 : Nat) = 2995 := by
  decide +kernel

#assert_std_axioms sigEncode_length ByteBridge.sumRange_succ sumRange_congr sumRange_testBit
  shiftRight_mod_two byte_shiftRight_mod_two toArray_getD getD_append_left getD_append_right
  getD_append_right_of_le extract_getD packBytes_getD rangeMap_congr tab_congr zNormOk_congr
  hintWeight_congr wApprox_congr w1Of_congr verifyDecoded_congr verifyDecoded_facts
  zNormOk_bounds sigEncode_bit sigEncode_z filter_range_length hintRows_succ hintRows_length
  hintWeight_eq hintRows_prefix hintRow_lt hintRows_lt getD_nat_append_right getD_nat_append_left
  getD_nat_lt range_map_getD hintBitUnpack_eq hintOnes_succ hintRow_increasing hintBitUnpack_pack
  verifyInternal_eq_true_iff verifyInternal_sigEncode verify_sigEncode
  tooth_hintBitPack_hint3 tooth_hintBitUnpack_hint3 tooth_overweight_hint_refused
  tooth_sigEncode_z_coefficient

end Dsig.Emit.MlDsa
