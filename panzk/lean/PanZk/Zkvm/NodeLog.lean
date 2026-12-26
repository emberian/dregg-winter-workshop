-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# A node's log after a power cut

A sequencer and a member of the committee write down what they sign before they send it (`solana-squared-node`, `wal.rs`). A record is a frame: four bytes of magic, the length of
its payload, its number, a checksum of number and payload, and the payload. An append is durable before the next begins. So when the machine stops, everything but the last append is on
the disk whole, and of that one any blocks may be missing, in the middle too: the file ends early, or it has zeros where the data did not arrive.

`scan` is that file's `scan`. `reads_after_a_power_cut`: whatever was left of the last append (`Left`), the log reads, and it has every record before it.

What it takes of the disk is that it writes in blocks no shorter than a header, 24 bytes, each of which arrives or does not (`Left.of_blocks`; a sector has 512). With single bytes missing it is false:
`tooth_single_bytes`. The other thing that it takes is `Unforged`: that no damaged frame passes for a whole one, at its beginning or, with a later number, inside. That is what the checksum is for. It is under a key
that the file begins with and that no record has (`durable.rs`, `HEAD`; here the key is in `C`), so a stranger whose bytes are in a frame makes neither half false but by guessing 64 bits.
A log from before the key had none: there a stranger could make the second half false, and the reader then calls the log damaged. Wherever a whole later frame begins,
also behind a damaged length that reaches or passes the end of the file, the reader does not end the log before it (`a_later_frame_is_not_cut_off`).
What a payload says is not modelled: here every payload is a record.
-/

namespace PanZk.Zkvm.NodeLog

abbrev Bytes := List UInt8

/-- `n` bytes of `x`, the lowest first. -/
def le : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, x => UInt8.ofNat (x % 256) :: le n (x / 256)

def val : Bytes → Nat
  | [] => 0
  | b :: t => b.toNat + 256 * val t

@[simp] theorem le_length : ∀ n x, (le n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [le, le_length n]

theorem val_le : ∀ n x, x < 256 ^ n → val (le n x) = x
  | 0, x, h => by simp at h; simp [le, val, h]
  | n + 1, x, h => by
    have : x / 256 < 256 ^ n := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact h)
    have low : (UInt8.ofNat (x % 256)).toNat = x % 256 := by simp
    rw [le, val, val_le n _ this, low]; omega

def zeros (n : Nat) : Bytes := List.replicate n 0

/-- Numbers with smaller bytes are smaller. -/
theorem val_mono : ∀ (a b : Bytes), (∀ i : Nat, (a[i]?.getD (0 : UInt8)).toNat ≤ (b[i]?.getD (0 : UInt8)).toNat) → val a ≤ val b
  | [], _, _ => Nat.zero_le _
  | x :: a, [], h => by
    have h0 := h 0
    have := val_mono a [] fun i => by simpa using h (i + 1)
    simp only [List.getElem?_cons_zero, List.getElem?_nil, Option.getD_some, Option.getD_none, UInt8.toNat_zero, val] at h0 this ⊢
    omega
  | x :: a, y :: b, h => by
    have h0 := h 0
    have := val_mono a b fun i => by simpa using h (i + 1)
    simp only [List.getElem?_cons_zero, Option.getD_some, val] at h0 ⊢
    omega

def magic : Bytes := [0x53, 0x53, 0x51, 0x57]

/-- The checksum of a number and a payload. -/
structure Sum where
  of : Nat → Bytes → Bytes
  length : ∀ n p, (of n p).length = 8

/-- The largest payload. -/
def most : Nat := 2 ^ 26

variable (C : Sum)

def frame (n : Nat) (p : Bytes) : Bytes := magic ++ (le 4 p.length ++ (le 8 n ++ (C.of n p ++ p)))

def lenOf (r : Bytes) : Nat := val ((r.drop 4).take 4)
def numberOf (r : Bytes) : Nat := val ((r.drop 8).take 8)
def sumOf (r : Bytes) : Bytes := (r.drop 16).take 8
def payloadOf (r : Bytes) : Bytes := (r.drop 24).take (lenOf r)

/-- A whole frame begins here. -/
def Whole (r : Bytes) : Prop := r.take 4 = magic ∧ 24 + lenOf r ≤ r.length ∧ sumOf r = C.of (numberOf r) (payloadOf r)

/-- `goes_on`: a whole frame of a later number begins somewhere after the first byte. -/
def GoesOn (r : Bytes) (n : Nat) : Prop := ∃ i, 1 ≤ i ∧ i < r.length ∧ Whole C (r.drop i) ∧ n < numberOf (r.drop i)

/-- `holed`: a part of the header did not arrive. -/
def Holed (r : Bytes) : Prop := r.take 1 = [0] ∨ sumOf r = zeros 8

open Classical in
/-- The payloads from here on, of which the first is number `n`; `none` when the log is damaged. -/
noncomputable def scan (n : Nat) (r : Bytes) : Option (List Bytes) :=
  if short : r.length < 24 then some []
  else if r.take 4 ≠ magic then if Holed r ∧ ¬GoesOn C r n then some [] else none
  else if most < lenOf r then none
  else if r.length < 24 + lenOf r then if GoesOn C r n then none else some []
  else if sumOf r ≠ C.of (numberOf r) (payloadOf r) then
    if (24 + lenOf r = r.length ∨ Holed r) ∧ ¬GoesOn C r n then some [] else none
  else if numberOf r ≠ n then none
  else (scan (n + 1) (r.drop (24 + lenOf r))).map (payloadOf r :: ·)
termination_by r.length
decreasing_by simp only [List.length_drop]; omega

/-! ## Frames read back -/

section
variable {C}

theorem frame_length (n : Nat) (p : Bytes) : (frame C n p).length = 24 + p.length := by
  simp [frame, magic, C.length]; omega

theorem head_magic (n : Nat) (p t : Bytes) : (frame C n p ++ t).take 4 = magic := by simp [frame, magic]

theorem head_len {p : Bytes} (n : Nat) (t : Bytes) (small : p.length ≤ most) : lenOf (frame C n p ++ t) = p.length := by
  have : ((frame C n p ++ t).drop 4).take 4 = le 4 p.length := by simp [frame, magic]
  rw [lenOf, this, val_le]; unfold most at small; omega

theorem head_number {n : Nat} (p t : Bytes) (few : n < 2 ^ 64) : numberOf (frame C n p ++ t) = n := by
  have : ((frame C n p ++ t).drop 8).take 8 = le 8 n := by simp [frame, magic]
  rw [numberOf, this, val_le]; omega

theorem head_sum (n : Nat) (p t : Bytes) : sumOf (frame C n p ++ t) = C.of n p := by
  simp [sumOf, frame, magic, List.drop_append, List.take_append, C.length]

theorem head_payload {p : Bytes} (n : Nat) (t : Bytes) (small : p.length ≤ most) : payloadOf (frame C n p ++ t) = p := by
  have : (frame C n p ++ t).drop 24 = p ++ t := by
    have h : (magic ++ (le 4 p.length ++ (le 8 n ++ C.of n p))).length = 24 := by simp [magic, C.length]
    have e : frame C n p ++ t = (magic ++ (le 4 p.length ++ (le 8 n ++ C.of n p))) ++ (p ++ t) := by simp [frame]
    rw [e]; exact List.drop_left' h
  rw [payloadOf, head_len n t small, this]; simp

/-- The log of these payloads, of which the first is number `n`. -/
def log (C : Sum) (n : Nat) : List Bytes → Bytes
  | [] => []
  | p :: l => frame C n p ++ log C (n + 1) l

/-- What was written whole is read, and then what is behind it. -/
theorem scan_log : ∀ (l : List Bytes) (n : Nat) (t : Bytes), (∀ p ∈ l, p.length ≤ most) → n + l.length ≤ 2 ^ 64 →
    scan C n (log C n l ++ t) = (scan C (n + l.length) t).map (l ++ ·)
  | [], n, t, _, _ => by simp [log]
  | p :: l, n, t, small, few => by
    have sp := small p (List.mem_cons_self ..)
    have hn : n < 2 ^ 64 := by simp only [List.length_cons] at few; omega
    rw [log, List.append_assoc, scan]
    have long : ¬(frame C n p ++ (log C (n + 1) l ++ t)).length < 24 := by rw [List.length_append, frame_length]; omega
    have fits : ¬(frame C n p ++ (log C (n + 1) l ++ t)).length < 24 + p.length := by rw [List.length_append, frame_length]; omega
    have rest : (frame C n p ++ (log C (n + 1) l ++ t)).drop (24 + p.length) = log C (n + 1) l ++ t := by rw [← frame_length (C := C) n p]; simp
    rw [dite_eq_right long, head_magic, head_len n _ sp, head_sum, head_number p _ hn, head_payload n _ sp, rest,
      scan_log l (n + 1) t (fun q hq => small q (List.mem_cons_of_mem _ hq)) (by simp only [List.length_cons] at few; omega)]
    simp only [ne_eq, not_true_eq_false, ite_false, fits, Nat.not_lt.2 sp, Option.map_map]
    have : n + 1 + l.length = n + (p :: l).length := by simp only [List.length_cons]; omega
    rw [this]; rfl

/-! ## What a power cut leaves -/

/-- **What may be there of the append `f`**: it may end early, and each byte is there (`here`) or reads as zero. What arrived and what did not lie in stretches: in any 24 bytes, as many as a header has, one
goes over into the other once at most. -/
structure Left (f r : Bytes) : Prop where
  shorter : r.length ≤ f.length
  part : ∃ here : Nat → Bool, (∀ i, i < r.length → r[i]? = if here i then f[i]? else some 0) ∧
    ∀ i j k, i < j → j < k → k < i + 24 → here i = here k → here j = here i

/-- **Any blocks may be missing.** A disk that writes blocks of `s` bytes, no fewer than 24, each whole or not at all and in any order, leaves that of an append, wherever in the file (`at_`) it began. -/
theorem Left.of_blocks {f r : Bytes} (s at_ : Nat) (large : 24 ≤ s) (shorter : r.length ≤ f.length) (block : Nat → Bool)
    (is : ∀ i, i < r.length → r[i]? = if block ((at_ + i) / s) then f[i]? else some 0) : Left f r := by
  refine ⟨shorter, fun i => block ((at_ + i) / s), is, fun i j k ij jk near same => ?_⟩
  have pos : 0 < s := by omega
  have a : (at_ + i) / s ≤ (at_ + j) / s := Nat.div_le_div_right (by omega)
  have b : (at_ + j) / s ≤ (at_ + k) / s := Nat.div_le_div_right (by omega)
  have c : (at_ + k) / s ≤ (at_ + i) / s + 1 := by
    rw [← Nat.add_div_right _ pos]; exact Nat.div_le_div_right (by omega)
  show block _ = block _
  rcases Nat.lt_or_ge ((at_ + i) / s) ((at_ + j) / s) with h | h
  · rw [show (at_ + j) / s = (at_ + k) / s by omega]; exact same.symm
  · rw [show (at_ + j) / s = (at_ + i) / s by omega]

/-- It ends early, at any byte. -/
theorem Left.short (f : Bytes) (k : Nat) : Left f (f.take k) :=
  ⟨by rw [List.length_take]; omega, fun _ => true, fun i h => by rw [List.length_take] at h; rw [List.getElem?_take, ite_eq_left (by omega), ite_eq_left rfl], fun _ _ _ _ _ _ _ => rfl⟩

/-- It has its length, and zeros from any byte on. -/
theorem Left.tail (f : Bytes) (k : Nat) (le : k ≤ f.length) : Left f (f.take k ++ zeros (f.length - k)) := by
  refine ⟨by simp only [List.length_append, List.length_take, zeros, List.length_replicate]; omega, fun i => decide (i < k), fun i h => ?_, fun i j l ij jl _ same => ?_⟩
  · simp only [List.length_append, List.length_take, zeros, List.length_replicate] at h
    simp only [zeros, List.getElem?_append, List.length_take, List.getElem?_take, List.getElem?_replicate, decide_eq_true_eq]
    by_cases hi : i < k
    · rw [ite_eq_left (by omega), ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right (by omega), ite_eq_right hi, ite_eq_left (by omega)]
  · simp only [decide_eq_decide] at same ⊢; omega

/-- Nothing in `r` passes for a whole frame that is not one: not at its beginning, nor inside with a later number than `n`. -/
def Unforged (C : Sum) (n : Nat) (r : Bytes) : Prop := ¬Whole C r ∧ ¬GoesOn C r n

theorem cut_holed {n : Nat} {r : Bytes} (u : Unforged C n r) (h : Holed r) (small : r.take 4 = magic → lenOf r ≤ most) : scan C n r = some [] := by
  rw [scan]
  split; · rfl
  split; · simp [h, u.2]
  rename_i is
  have is : r.take 4 = magic := Classical.not_not.1 is
  rw [ite_eq_right (Nat.not_lt.2 (small is))]
  split; · exact ite_eq_right u.2
  rename_i fits
  have bad : sumOf r ≠ C.of (numberOf r) (payloadOf r) := fun e => u.1 ⟨is, by omega, e⟩
  rw [ite_eq_left bad, ite_eq_left ⟨Or.inr h, u.2⟩]

theorem cut_at_end {n : Nat} {r : Bytes} (u : Unforged C n r) (is : r.take 4 = magic) (small : lenOf r ≤ most) (ends : r.length ≤ 24 + lenOf r) :
    scan C n r = some [] := by
  rw [scan]
  split; · rfl
  rw [ite_eq_right (by simp [is]), ite_eq_right (Nat.not_lt.2 small)]
  split; · exact ite_eq_right u.2
  have bad : sumOf r ≠ C.of (numberOf r) (payloadOf r) := fun e => u.1 ⟨is, by omega, e⟩
  rw [ite_eq_left bad, ite_eq_left ⟨Or.inl (by omega), u.2⟩]

/-- What is left of an append reads as nothing, unless it is all there. -/
theorem left_reads {n : Nat} {p r : Bytes} (small : p.length ≤ most) (left : Left (frame C n p) r) (u : r ≠ frame C n p → Unforged C n r) :
    r = frame C n p ∨ scan C n r = some [] := by
  by_cases same : r = frame C n p
  · exact Or.inl same
  refine Or.inr ?_
  have u := u same
  have size := frame_length (C := C) n p
  have len := head_len (C := C) n [] small
  have mag := head_magic (C := C) n p []
  rw [List.append_nil] at len mag
  obtain ⟨shorter, here, is, once⟩ := left
  by_cases tiny : r.length < 24
  · rw [scan, dite_eq_left tiny]
  by_cases h0 : here 0 = true
  · by_cases h7 : here 7 = true
    · -- The magic and the length are there, so the frame is known to end where the file does.
      have all : ∀ i, i < 8 → r[i]? = (frame C n p)[i]? := fun i hi => by
        have : here i = true := by
          by_cases a : i = 0
          · rw [a]; exact h0
          by_cases b : i = 7
          · rw [b]; exact h7
          · rw [once 0 i 7 (by omega) (by omega) (by omega) (h0.trans h7.symm)]; exact h0
        rw [is i (by omega), ite_eq_left this]
      have f4 : r.take 4 = (frame C n p).take 4 := by
        apply List.ext_getElem?; intro i
        rw [List.getElem?_take, List.getElem?_take]
        split
        · exact all i (by omega)
        · rfl
      have l : lenOf r = p.length := by
        rw [← len, lenOf, lenOf]; congr 1
        apply List.ext_getElem?; intro i
        rw [List.getElem?_take, List.getElem?_take]
        split
        · rw [List.getElem?_drop, List.getElem?_drop]; exact all _ (by omega)
        · rfl
      exact cut_at_end u (f4.trans mag) (by rw [l]; exact small) (by rw [l]; omega)
    · -- The checksum is not.
      have none_ : ∀ i, 16 ≤ i → i < 24 → r[i]? = some 0 := fun i a b => by
        have : ¬ here i = true := fun h => h7 ((once 0 7 i (by omega) (by omega) (by omega) (h0.trans h.symm)).trans h0)
        rw [is i (by omega), ite_eq_right this]
      refine cut_holed u (Or.inr ?_) fun _ => ?_
      · apply List.ext_getElem?; intro i
        rw [sumOf, zeros, List.getElem?_take, List.getElem?_replicate]
        split
        · rw [List.getElem?_drop]; exact none_ _ (by omega) (by omega)
        · rfl
      · refine Nat.le_trans (val_mono _ _ fun i => ?_) (len ▸ small)
        simp only [List.getElem?_take, List.getElem?_drop]
        by_cases hi : i < 4
        · rw [ite_eq_left hi, ite_eq_left hi, is (4 + i) (by omega)]
          split
          · exact Nat.le_refl _
          · exact Nat.zero_le _
        · rw [ite_eq_right hi, ite_eq_right hi]; exact Nat.le_refl _
  · -- The first byte is not.
    have z : r[0]? = some 0 := by rw [is 0 (by omega), ite_eq_right h0]
    cases r with
    | nil => cases z
    | cons x t =>
      obtain rfl : x = 0 := by simpa using z
      exact cut_holed u (Or.inl (by simp)) fun e => by simp [magic] at e

/-- **With single bytes missing the log need not read.** Of a header without its second byte, and with all else there, nobody can say that it did not arrive: the reader calls the log damaged. (`C` is any
checksum that is not zero there.) So a disk's block has to hold a header. -/
theorem tooth_single_bytes {n : Nat} {p : Bytes} (some_ : C.of n p ≠ zeros 8) : scan C n ((frame C n p).set 1 0) = none := by
  have e : (frame C n p).set 1 0 = [0x53, 0, 0x51, 0x57] ++ (le 4 p.length ++ (le 8 n ++ (C.of n p ++ p))) := by simp [frame, magic]
  have s : sumOf ([0x53, 0, 0x51, 0x57] ++ (le 4 p.length ++ (le 8 n ++ (C.of n p ++ p)))) = C.of n p := by simp [sumOf, List.drop_append, List.take_append, C.length]
  have long : ¬ ([0x53, 0, 0x51, 0x57] ++ (le 4 p.length ++ (le 8 n ++ (C.of n p ++ p)))).length < 24 := by simp [C.length]; omega
  rw [e, scan, dite_eq_right long, ite_eq_left (by simp [magic]), ite_eq_right]
  rintro ⟨h | h, -⟩
  · simp at h
  · exact some_ (s.symm.trans h)

/-- **Whatever a power cut left of the last append, the log reads, and has every record before it**; and that one too, if it was all there. What a power cut leaves is `Left`: any of the disk's blocks,
none of them shorter than a header (`Left.of_blocks`). -/
theorem reads_after_a_power_cut {l : List Bytes} {p r : Bytes} (small : ∀ q ∈ p :: l, q.length ≤ most) (few : l.length < 2 ^ 64)
    (left : Left (frame C l.length p) r) (u : r ≠ frame C l.length p → Unforged C l.length r) :
    scan C 0 (log C 0 l ++ r) = some l ∨ scan C 0 (log C 0 l ++ r) = some (l ++ [p]) := by
  have old : ∀ q ∈ l, q.length ≤ most := fun q hq => small q (List.mem_cons_of_mem _ hq)
  have sp := small p (List.mem_cons_self ..)
  rw [scan_log l 0 r old (by omega), Nat.zero_add]
  rcases left_reads sp left u with same | none
  · have one := scan_log (C := C) [p] l.length [] (by simpa using sp) (by simp only [List.length_singleton]; omega)
    have nothing : scan C (l.length + [p].length) [] = some [] := by rw [scan]; simp
    rw [nothing] at one
    simp only [log, List.append_nil] at one
    exact Or.inr (by rw [same, one]; rfl)
  · exact Or.inl (by rw [none]; simp)

/-- At the end of any nonempty gap the reader can recover a later frame.
Its header, checksum and payload decode independently of any bytes after it. -/
theorem goesOn_after_gap {n later : Nat} {p : Bytes} (gap tail : Bytes)
    (nonempty : 1 ≤ gap.length) (ahead : n < later) (fits : later < 2 ^ 64)
    (small : p.length ≤ most) :
    GoesOn C (gap ++ (frame C later p ++ tail)) n := by
  refine ⟨gap.length, nonempty, ?_, ?_⟩
  · rw [List.length_append, List.length_append, frame_length]
    omega
  rw [List.drop_left]
  refine ⟨⟨head_magic _ _ _, ?_, ?_⟩, ?_⟩
  · rw [head_len _ _ small, List.length_append, frame_length]
    omega
  · rw [head_sum, head_number _ _ fits, head_payload _ _ small]
  · rw [head_number _ _ fits]
    exact ahead

theorem scan_goes_on {n : Nat} {r : Bytes} (g : GoesOn C r n) : scan C n r ≠ some [] := by
  have long : ¬ r.length < 24 := by
    obtain ⟨i, _, _, w, _⟩ := g
    have := w.2.1
    rw [List.length_drop] at this; omega
  rw [scan, dite_eq_right long]
  split
  · simp [g]
  split
  · simp
  split
  · simp [g]
  split
  · simp [g]
  split <;> simp

/-- **A record is not cut off with what is damaged before it.** Where a whole frame of a later number begins anywhere in what follows the records `l`, the log does not read as `l`: it is damaged, or it goes on. -/
theorem a_later_frame_is_not_cut_off {l : List Bytes} {r : Bytes} (small : ∀ p ∈ l, p.length ≤ most) (few : l.length ≤ 2 ^ 64)
    (g : GoesOn C r l.length) : scan C 0 (log C 0 l ++ r) ≠ some l := by
  rw [scan_log l 0 r small (by omega), Nat.zero_add]
  intro h
  obtain ⟨t, e, same⟩ := Option.map_eq_some_iff.1 h
  have none : t = [] := by simpa using same
  exact scan_goes_on g (none ▸ e)

/-- A zero byte alone can be a torn tail. Leave a later frame behind
the same byte and the scanner must report damage to the entire log. -/
#tooth gap_before_later_frame_refused :
    ∀ (C : Sum) (l : List Bytes) (later : Nat) (p tail : Bytes),
      (∀ q ∈ l, q.length ≤ most) → l.length < later → later < 2 ^ 64 → p.length ≤ most →
      scan C 0 (log C 0 l ++ [0]) = some l ∧
      scan C 0 (log C 0 l ++ (0 :: (frame C later p ++ tail))) = none := by
  intro C l later p tail old ahead fits small
  have few : 0 + l.length ≤ 2 ^ 64 := by omega
  rw [scan_log _ _ _ old few, scan_log _ _ _ old few, Nat.zero_add]
  constructor
  · rw [scan, dite_eq_left (by decide)]
    simp
  · have g : GoesOn C (0 :: (frame C later p ++ tail)) l.length :=
      goesOn_after_gap [0] tail (by decide) ahead fits small
    have long : ¬ (0 :: (frame C later p ++ tail)).length < 24 := by
      rw [List.length_cons, List.length_append, frame_length]
      omega
    rw [scan, dite_eq_right long, ite_eq_left (by simp [magic])]
    simp [g]

#assert_std_axioms goesOn_after_gap scan_goes_on a_later_frame_is_not_cut_off gap_before_later_frame_refused

/-- Where not even the header arrived nothing can pass for a frame, whatever the checksum is. -/
theorem unforged_short {n : Nat} {r : Bytes} (short : r.length < 24) : Unforged C n r :=
  ⟨fun w => by have := w.2.1; omega, fun ⟨i, _, _, w, _⟩ => by have := w.2.1; rw [List.length_drop] at this; omega⟩

theorem reads_after_a_cut_header {l : List Bytes} {p : Bytes} (small : ∀ q ∈ p :: l, q.length ≤ most) (few : l.length < 2 ^ 64) {k : Nat} (short : k < 24) :
    scan C 0 (log C 0 l ++ (frame C l.length p).take k) = some l := by
  have len : ((frame C l.length p).take k).length < 24 := by rw [List.length_take]; omega
  have none : scan C l.length ((frame C l.length p).take k) = some [] := by rw [scan, dite_eq_left len]
  rw [scan_log l 0 _ (fun q hq => small q (List.mem_cons_of_mem _ hq)) (by omega), Nat.zero_add, none]; simp

end

end PanZk.Zkvm.NodeLog
