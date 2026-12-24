-- SPDX-License-Identifier: AGPL-3.0-or-later
/-!
# A node's log after a power cut

A sequencer and a member of the committee write down what they sign before they send it (`solana-squared-node`, `wal.rs`). A record is a frame: four bytes of magic, the length of
its payload, its number, a checksum of number and payload, and the payload. An append is durable before the next begins. So when the machine stops, everything but the last append is on
the disk whole, and of that one a part may be missing: the file ends early, or it has its new length and zeros where the data did not arrive.

`scan` is that file's `scan`. `reads_after_a_power_cut`: whatever of these was left of the last append, the log reads, and it has every record before it.

What it takes is `Unforged`: that no damaged frame passes for a whole one, at its beginning or, with a later number, inside. That is what the checksum is for. It has no key, so a stranger
whose bytes are in a frame can make the second half false; the reader may then call the log damaged. And it is of a power cut alone: a length that a disk's error made larger, in the
middle of a log, is taken for an unfinished append, and what follows it is lost.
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

theorem val_cut : ∀ (a : Bytes) (j m : Nat), val (a.take j ++ zeros m) ≤ val a
  | a, 0, m => by
    have : val (zeros m) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [zeros, List.replicate_succ, val] at ih ⊢; simp [ih]
    simp [this]
  | [], j + 1, m => by have := val_cut [] 0 m; simpa using this
  | b :: a, j + 1, m => by have := val_cut a j m; simp only [List.take_succ_cons, List.cons_append, val]; omega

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
  else if r.length < 24 + lenOf r then some []
  else if sumOf r ≠ C.of (numberOf r) (payloadOf r) then
    if 24 + lenOf r = r.length ∨ (Holed r ∧ ¬GoesOn C r n) then some [] else none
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

/-- What may be there of the append `f`: it ends early, or it has its length and zeros at its end or at its beginning. -/
inductive Left (f : Bytes) : Bytes → Prop
  | short (k : Nat) : Left f (f.take k)
  | tail (k : Nat) : k ≤ f.length → Left f (f.take k ++ zeros (f.length - k))
  | front (k : Nat) : k ≤ f.length → Left f (zeros k ++ f.drop k)

/-- Nothing in `r` passes for a whole frame that is not one: not at its beginning, nor inside with a later number than `n`. -/
def Unforged (C : Sum) (n : Nat) (r : Bytes) : Prop := ¬Whole C r ∧ ¬GoesOn C r n

theorem cut_holed {n : Nat} {r : Bytes} (u : Unforged C n r) (h : Holed r) (small : r.take 4 = magic → lenOf r ≤ most) : scan C n r = some [] := by
  rw [scan]
  split; · rfl
  split; · simp [h, u.2]
  rename_i is
  have is : r.take 4 = magic := Classical.not_not.1 is
  rw [ite_eq_right (Nat.not_lt.2 (small is))]
  split; · rfl
  rename_i fits
  have bad : sumOf r ≠ C.of (numberOf r) (payloadOf r) := fun e => u.1 ⟨is, by omega, e⟩
  rw [ite_eq_left bad, ite_eq_left (Or.inr ⟨h, u.2⟩)]

theorem cut_at_end {n : Nat} {r : Bytes} (u : Unforged C n r) (is : r.take 4 = magic) (small : lenOf r ≤ most) (ends : r.length ≤ 24 + lenOf r) :
    scan C n r = some [] := by
  rw [scan]
  split; · rfl
  rw [ite_eq_right (by simp [is]), ite_eq_right (Nat.not_lt.2 small)]
  split; · rfl
  have bad : sumOf r ≠ C.of (numberOf r) (payloadOf r) := fun e => u.1 ⟨is, by omega, e⟩
  rw [ite_eq_left bad, ite_eq_left (Or.inl (by omega))]

theorem take_take_append {f z : Bytes} {k a b : Nat} (h : a + b ≤ k) (l : k ≤ f.length) : ((f.take k ++ z).drop a).take b = (f.drop a).take b := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_take]
  by_cases hi : i < b
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right hi, ite_eq_right hi]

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
  cases left with
  | short k =>
    have less : k < (frame C n p).length := Nat.lt_of_not_le fun h => same (List.take_of_length_le h)
    by_cases tiny : k < 24
    · rw [scan, dite_eq_left (by rw [List.length_take]; omega)]
    · have f4 := take_take_append (f := frame C n p) (z := []) (k := k) (a := 0) (b := 4) (by omega) (by omega)
      have f8 := take_take_append (f := frame C n p) (z := []) (k := k) (a := 4) (b := 4) (by omega) (by omega)
      simp only [List.append_nil, List.drop_zero] at f4 f8
      have l : lenOf ((frame C n p).take k) = p.length := by rw [lenOf, f8]; exact len
      exact cut_at_end u (f4.trans mag) (by rw [l]; exact small) (by rw [l, List.length_take]; omega)
  | tail k le =>
    by_cases head : 8 ≤ k
    · have f4 := take_take_append (f := frame C n p) (z := zeros ((frame C n p).length - k)) (k := k) (a := 0) (b := 4) (by omega) le
      have f8 := take_take_append (f := frame C n p) (z := zeros ((frame C n p).length - k)) (k := k) (a := 4) (b := 4) (by omega) le
      simp only [List.drop_zero] at f4
      have l : lenOf ((frame C n p).take k ++ zeros ((frame C n p).length - k)) = p.length := by rw [lenOf, f8]; exact len
      refine cut_at_end u (f4.trans mag) (by rw [l]; exact small) ?_
      rw [l, List.length_append, List.length_take, zeros, List.length_replicate]; omega
    · refine cut_holed u (Or.inr ?_) fun _ => ?_
      · apply List.ext_getElem?
        intro i
        simp only [sumOf, zeros, List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_take, List.getElem?_replicate]
        by_cases hi : i < 8
        · rw [ite_eq_left hi, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hi]
        · rw [ite_eq_right hi, ite_eq_right hi]
      · refine Nat.le_trans ?_ (len ▸ small)
        have : ((((frame C n p).take k ++ zeros ((frame C n p).length - k))).drop 4).take 4 = (((frame C n p).drop 4).take 4).take (k - 4) ++ zeros (4 - (k - 4)) := by
          apply List.ext_getElem?
          intro i
          simp only [zeros, List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_take, List.length_drop, List.getElem?_replicate]
          by_cases hi : i < 4
          · by_cases hk : i < k - 4
            · rw [ite_eq_left hi, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left hk, ite_eq_left hi]
            · rw [ite_eq_left hi, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_right hi, ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [lenOf, this]
        exact val_cut _ _ _
  | front k le =>
    cases k with
    | zero => exact absurd (by simp [zeros]) same
    | succ k => exact cut_holed u (Or.inl (by simp [zeros, List.replicate_succ])) fun is => by simp [zeros, List.replicate_succ, magic] at is

/-- **Whatever a power cut left of the last append, the log reads, and has every record before it**; and that one too, if it was all there. -/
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
