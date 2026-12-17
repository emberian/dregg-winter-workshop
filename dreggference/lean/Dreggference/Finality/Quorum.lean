-- SPDX-License-Identifier: AGPL-3.0-or-later
import Std

/-!
Ethereum Fulu sync committee selection in consensus/src/bin/eth_replay/mod.rs.
The input is an authenticated ordered vector of keys and a 64-byte bitvector.
Positions have unit weight. A repeated public key contributes at each indicated
position. The aggregate signs the attested beacon header's signing root.

This module proves the selector and its conditional counting consequences.
The host separately authenticates the committee, fork and signing duty, BLS
aggregate, key registration, finalized branch and execution opening. Sync
committee signatures are not Casper votes. In particular, an assumption about
honest signing for one fixed duty says nothing about unrelated signing duties.
-/

namespace Dreggference.Finality.Quorum

set_option autoImplicit false

abbrev Position := Fin 512
abbrev Bitmap := Position → Bool
abbrev Committee (α : Type) := Position → α

variable {α β : Type}

/-- SSZ bit i is in byte i/8, least significant bit first. -/
def unpack (wire : ByteArray) (h : wire.size = 64) : Bitmap :=
  fun i => (wire.get (i.val / 8) (by have := i.isLt; omega)).toNat.testBit (i.val % 8)

def decode (wire : ByteArray) : Option Bitmap :=
  if h : wire.size = 64 then some (unpack wire h) else none

private def packByte (m : Bitmap) (j : Fin 64) : UInt8 :=
  let bits := List.ofFn (fun k : Fin 8 => m ⟨8 * j.val + k.val, by omega⟩)
  UInt8.ofBitVec (BitVec.cast (by simp [bits]) (BitVec.ofBoolListLE bits))

/-- Every bitmap in the model has a concrete 64-byte SSZ representation. -/
def encode (m : Bitmap) : ByteArray := ⟨Array.ofFn (packByte m)⟩

theorem encode_size (m : Bitmap) : (encode m).size = 64 := Array.size_ofFn

private theorem packByte_bit (m : Bitmap) (j : Fin 64) (k : Nat) (h : k < 8) :
    (packByte m j).toNat.testBit k = m ⟨8 * j.val + k, by omega⟩ := by
  unfold packByte
  dsimp only
  rw [UInt8.toNat_ofBitVec, BitVec.toNat_cast, BitVec.testBit_toNat,
      BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using h), List.getElem_ofFn]
  rfl

theorem unpack_encode (m : Bitmap) : unpack (encode m) (encode_size m) = m := by
  funext i
  simp only [unpack, encode, ByteArray.get, Array.getElem_ofFn]
  rw [packByte_bit _ _ _ (Nat.mod_lt _ (by decide))]
  exact congrArg m (Fin.ext (Nat.div_add_mod i.val 8))

theorem decode_encode (m : Bitmap) : decode (encode m) = some m := by
  rw [decode, dite_eq_left (encode_size m), unpack_encode]

theorem encode_unpack (wire : ByteArray) (h : wire.size = 64) :
    encode (unpack wire h) = wire := by
  cases wire with
  | mk bytes =>
    change bytes.size = 64 at h
    apply ByteArray.ext
    apply Array.ext (by simp [encode, h])
    intro j hj hj'
    change j < bytes.size at hj'
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat]
    have nat (v : UInt8) : v.toBitVec.toNat = v.toNat := rfl
    simp only [nat, encode, Array.getElem_ofFn, packByte_bit _ _ k hk,
      unpack, ByteArray.get, Nat.mul_add_div (by decide : 8 > 0), Nat.div_eq_of_lt hk,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

def positions (m : Bitmap) := (List.finRange 512).filter m

def count (m : Bitmap) := (positions m).length

def quorum (m : Bitmap) : Bool := decide (3 * count m ≥ 2 * 512)

def participants (keys : Committee α) (m : Bitmap) : List α :=
  (positions m).map keys

def roster (keys : Array α) (h : keys.size = 512) : Committee α :=
  fun i => keys[i.val]'(by have := i.isLt; omega)

/-- Return the exact list to aggregate, preserving multiplicity and order.
A positive result is a structural precondition to signature verification. -/
def select? (keys : Array α) (wire : ByteArray) : Option (List α) := do
  if h : keys.size = 512 then
    let m ← decode wire
    if quorum m then some (participants (roster keys h) m) else none
  else none

theorem decode_exact {wire : ByteArray} {m : Bitmap} :
    decode wire = some m ↔ ∃ h : wire.size = 64, m = unpack wire h := by
  unfold decode
  split <;> simp_all [eq_comm]

theorem mem_positions (m : Bitmap) (i : Position) :
    i ∈ positions m ↔ m i = true := by
  simp [positions, List.mem_finRange]

theorem positions_ordered (m : Bitmap) :
    (positions m).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange 512).filter m

theorem positions_distinct (m : Bitmap) : (positions m).Nodup :=
  (List.nodup_finRange 512).filter m

theorem count_bound (m : Bitmap) : count m ≤ 512 := by
  simpa [count, positions] using List.length_filter_le m (List.finRange 512)

theorem quorum_iff (m : Bitmap) : quorum m = true ↔ 342 ≤ count m := by
  rw [quorum, decide_eq_true_eq]
  omega

theorem select_exact {keys : Array α} {wire : ByteArray} {selected : List α} :
    select? keys wire = some selected ↔
      ∃ (hk : keys.size = 512) (hw : wire.size = 64),
        342 ≤ count (unpack wire hw) ∧
        selected = participants (roster keys hk) (unpack wire hw) := by
  unfold select? decode
  split
  · next hk =>
    split
    · next hw =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · next yes =>
        constructor
        · intro eq
          exact ⟨hk, hw, (quorum_iff _).mp yes, (Option.some.inj eq).symm⟩
        · rintro ⟨_,_,_,eq⟩
          exact congrArg some eq.symm
      · next no =>
        constructor
        · intro eq; cases eq
        · rintro ⟨_, _, yes, _⟩
          exact False.elim (no ((quorum_iff _).mpr yes))
    · simp_all
  · simp_all

private theorem mask_iff (word offset : Nat) :
    word.testBit offset = true ↔ word &&& (1 <<< offset) ≠ 0 := by
  rw [Nat.one_shiftLeft]
  constructor
  · intro bit eq
    have := congrArg (fun x : Nat => x.testBit offset) eq
    simp [Nat.testBit_and, bit] at this
  · intro nz
    cases bit : word.testBit offset with
    | true => rfl
    | false =>
      apply False.elim
      apply nz
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases h : offset = k
      · subst k; simp [Nat.testBit_and, bit]
      · simp [Nat.testBit_and, h]

/-- Same byte index and mask as the native verifier. Since i % 8 < 8,
the mask and the selected byte both fit in eight bits. -/
theorem wire_position (wire : ByteArray) (h : wire.size = 64) (i : Position) :
    i ∈ positions (unpack wire h) ↔
      (wire.get (i.val / 8) (by have := i.isLt; omega)).toNat &&& (1 <<< (i.val % 8)) ≠ 0 := by
  rw [mem_positions]
  exact mask_iff _ _

theorem participants_length (keys : Committee α) (m : Bitmap) :
    (participants keys m).length = count m := by simp [count, participants]

/-- Equivalent to the scalar gate on the length of the actual aggregate
input. The 512 upper bound follows from construction of the position set. -/
theorem threshold (keys : Committee α) (m : Bitmap) :
    quorum m = true ↔
      342 ≤ (participants keys m).length ∧ (participants keys m).length ≤ 512 := by
  rw [participants_length, quorum_iff]
  exact ⟨fun h => ⟨h, count_bound m⟩, And.left⟩

theorem multiplicity [DecidableEq α] (keys : Committee α) (m : Bitmap) (key : α) :
    (participants keys m).count key = count (fun i => keys i == key && m i) := by
  simp only [participants, List.count_eq_countP, List.countP_eq_length_filter,
    List.filter_map, List.length_map, count, positions, List.filter_filter, Function.comp_def]

theorem repeated_key (k : α) (m : Bitmap) :
    participants (fun _ => k) m = List.replicate (count m) k :=
  List.map_const

def overlap (a b : Bitmap) : Bitmap := fun i => a i && b i

private theorem inclusion (a b : Bitmap) (xs : List Position) :
    (xs.filter a).length + (xs.filter b).length =
      (xs.filter (fun i => a i || b i)).length + (xs.filter (overlap a b)).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases ha : a i <;> cases hb : b i <;>
      simp only [List.filter_cons, overlap, ha, hb, Bool.false_or, Bool.false_and,
        Bool.true_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.length_cons] at * <;>
      omega

theorem inclusion_exclusion (a b : Bitmap) :
    count a + count b = count (fun i => a i || b i) + count (overlap a b) :=
  inclusion a b (List.finRange 512)

theorem overlap_bound (a b : Bitmap) :
    count a + count b ≤ 512 + count (overlap a b) := by
  rw [inclusion_exclusion]
  exact Nat.add_le_add_right (count_bound _) _

theorem overlap_min {a b : Bitmap} (qa : quorum a = true) (qb : quorum b = true) :
    172 ≤ count (overlap a b) := by
  rw [quorum_iff] at qa qb
  have := overlap_bound a b
  omega

/-- Faults are charged once per occupied position, including repeats. -/
def faults (keys : Committee α) (bad : α → Bool) : Bitmap := fun i => bad (keys i)

def honest (keys : Committee α) (bad : α → Bool) (m : Bitmap) : Bitmap :=
  fun i => m i && !bad (keys i)

private theorem remove_faults (keys : Committee α) (bad : α → Bool)
    (m : Bitmap) (xs : List Position) :
    (xs.filter m).length ≤
      (xs.filter (honest keys bad m)).length + (xs.filter (faults keys bad)).length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    cases hm : m i <;> cases hk : bad (keys i) <;>
      simp only [List.filter_cons, honest, faults, hm, hk, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.length_cons] at * <;>
      omega

theorem honest_bound (keys : Committee α) (bad : α → Bool) (m : Bitmap) :
    count m ≤ count (honest keys bad m) + count (faults keys bad) :=
  remove_faults keys bad m (List.finRange 512)

private theorem honest_member {keys : Committee α} {bad : α → Bool} {m : Bitmap}
    (enough : count (faults keys bad) < count m) :
    ∃ i ∈ positions m, bad (keys i) = false := by
  have bound := honest_bound keys bad m
  have pos : 0 < (positions (honest keys bad m)).length := by
    change 0 < count (honest keys bad m)
    omega
  obtain ⟨i, hi⟩ := List.length_pos_iff_exists_mem.mp pos
  rw [mem_positions] at hi
  exact ⟨i, by simpa [mem_positions, honest] using hi⟩

theorem honest_overlap {keys : Committee α} {bad : α → Bool} {a b : Bitmap}
    (budget : count (faults keys bad) < 172)
    (qa : quorum a = true) (qb : quorum b = true) :
    ∃ i ∈ positions a, i ∈ positions b ∧ bad (keys i) = false := by
  obtain ⟨i, both, good⟩ := honest_member (Nat.lt_of_lt_of_le budget (overlap_min qa qb))
  simp only [mem_positions, overlap, Bool.and_eq_true] at both
  exact ⟨i, (mem_positions _ _).mpr both.1, (mem_positions _ _).mpr both.2, good⟩

/-- External aggregate verification must imply participation of every
selected key on this precise signing root and duty. -/
def Signed (keys : Committee α) (signed : α → β → Prop) (m : Bitmap) (root : β) :=
  ∀ key ∈ participants keys m, signed key root

theorem honest_support {keys : Committee α} {bad : α → Bool} {m : Bitmap}
    {signed : α → β → Prop} {root : β}
    (budget : count (faults keys bad) < 342)
    (q : quorum m = true) (auth : Signed keys signed m root) :
    ∃ i ∈ positions m, bad (keys i) = false ∧ signed (keys i) root := by
  obtain ⟨i, hi, ok⟩ := honest_member (Nat.lt_of_lt_of_le budget ((quorum_iff _).mp q))
  exact ⟨i, hi, ok, auth _ (List.mem_map_of_mem hi)⟩

/-- Only compare the same authenticated committee and the same duty.
The honest-key discipline here is an explicit assumption. It cannot
be inferred from the bitmaps or an aggregate signature. -/
theorem agreement {keys : Committee α} {bad : α → Bool} {a b : Bitmap}
    {signed : α → β → Prop} {left right : β}
    (budget : count (faults keys bad) < 172)
    (unique : ∀ k, bad k = false → ∀ x y, signed k x → signed k y → x = y)
    (qa : quorum a = true) (qb : quorum b = true)
    (sa : Signed keys signed a left) (sb : Signed keys signed b right) :
    left = right := by
  obtain ⟨i, ia, ib, good⟩ := honest_overlap budget qa qb
  exact unique _ good _ _ (sa _ (List.mem_map_of_mem ia)) (sb _ (List.mem_map_of_mem ib))

/-- Link the single-duty law directly to the two wire selections. No
shared fault budget is inferred across committee rotations. -/
theorem wire_agreement {keys : Array α} (hk : keys.size = 512)
    {bad : α → Bool} {a b : ByteArray} {signed : α → β → Prop} {left right : β}
    {ka kb : List α}
    (budget : count (faults (roster keys hk) bad) < 172)
    (unique : ∀ k, bad k = false → ∀ x y, signed k x → signed k y → x = y)
    (first : select? keys a = some ka) (second : select? keys b = some kb)
    (sa : ∀ k ∈ ka, signed k left) (sb : ∀ k ∈ kb, signed k right) :
    left = right := by
  obtain ⟨_, ha, qa, ea⟩ := select_exact.mp first
  obtain ⟨_, hb, qb, eb⟩ := select_exact.mp second
  rw [ea] at sa
  rw [eb] at sb
  exact agreement budget unique ((quorum_iff (unpack a ha)).mpr qa)
    ((quorum_iff (unpack b hb)).mpr qb) sa sb

private theorem interval_length (n lo hi : Nat) :
    ((List.finRange n).filter (fun i => decide (lo ≤ i.val ∧ i.val < hi))).length =
      min n hi - lo := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.filter_append, List.length_append,
      List.filter_map, List.length_map]
    simp only [Function.comp_def, Fin.val_castSucc, List.filter_cons, Fin.val_last,
      List.filter_nil, decide_eq_true_eq, ih]
    split <;> simp only [List.length_nil, List.length_cons] <;> omega

def interval (lo hi : Nat) : Bitmap := fun i => decide (lo ≤ i.val ∧ i.val < hi)

theorem count_interval (lo hi : Nat) :
    count (interval lo hi) = min 512 hi - lo :=
  interval_length 512 lo hi

theorem threshold_sharp :
    quorum (interval 0 341) = false ∧ quorum (interval 0 342) = true := by
  rw [Bool.eq_false_iff, ne_eq, quorum_iff, quorum_iff, count_interval, count_interval]
  decide

theorem overlap_sharp :
    quorum (interval 0 342) = true ∧ quorum (interval 170 512) = true ∧
    count (overlap (interval 0 342) (interval 170 512)) = 172 := by
  have h : overlap (interval 0 342) (interval 170 512) = interval 170 342 := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [overlap, interval, Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [h, quorum_iff, quorum_iff, count_interval, count_interval, count_interval]
  decide

/-- Tightness at the level of the signing assumptions. One faulty key
occupies all 172 shared positions. The other two keys each sign just
one root. Both quorums have compatible per-position signature facts,
yet the roots differ. This is an abstract committee, not a claim about
the probability of sampling it or a forgery of any aggregate. -/
theorem one_faulty_key :
    ∃ (keys : Committee (Bool × Bool)) (bad : Bool × Bool → Bool)
      (signed : Bool × Bool → Bool → Prop) (a b : Bitmap),
      (∀ k, bad k = true ↔ k = (true,true)) ∧
      count (faults keys bad) = 172 ∧
      (∀ k, bad k = false → ∀ x y, signed k x → signed k y → x = y) ∧
      quorum a = true ∧ quorum b = true ∧
      Signed keys signed a true ∧ Signed keys signed b false := by
  let a := interval 0 342
  let b := interval 170 512
  let keys : Committee (Bool × Bool) := fun i => (a i, b i)
  let bad : Bool × Bool → Bool := fun k => k.1 && k.2
  let signed : Bool × Bool → Bool → Prop :=
    fun k root => if root then k.1 = true else k.2 = true
  obtain ⟨qa, qb, size⟩ := overlap_sharp
  refine ⟨keys, bad, signed, a, b, ?_, size, ?_, qa, qb, ?_, ?_⟩
  · rintro ⟨x,y⟩
    simp [bad]
  · rintro ⟨x,y⟩ h s t
    cases x <;> cases y <;> cases s <;> cases t <;> simp [bad, signed] at h ⊢
  · intro k mem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
    exact (mem_positions a i).mp hi
  · intro k mem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
    exact (mem_positions b i).mp hi

end Dreggference.Finality.Quorum
