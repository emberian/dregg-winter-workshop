import PanZk.WitnessedCall.Json
import Dsig.Tactics.StdAxioms

/-! # `PanZk.WitnessedCall.TextScan` — the string-body automaton a witnessed call's circuit runs

A hole of a request body is a hidden run of bytes `b` between two literal chunks. The run is a
filled value exactly when `b = esc s` for a UTF-8 string `s` (`strBody (b ++ [34])` reads it back
as `s`, `Json.lean`). This file gives that condition as a sixteen-state automaton over the raw
bytes of the run, the form a circuit can check one byte at a time with a table read.

States: `0 .. 7` are "plain text" with the UTF-8 automaton (`utf8Step`) in state `u`; `8` after a
backslash; `9 .. 11` after `\u`, `\u0`, `\u00`; `12` after `\u000`, `13` after `\u001`; `15`
refused (absorbing). State `14` is a second automaton sharing the table: a header value
(`HeaderSafe`, printable ASCII and space), which stays in `14`. Only the canonical escapes of `escByte` are
accepted: the seven short escapes and `\u00XY` in lowercase for the control bytes without a short
form. The UTF-8 automaton runs over the raw bytes; escapes are ASCII and keep its state
(`utf8Run_esc`), so it accepts the run iff it accepts the decoded value.

* `strScanRun_esc`: from a plain-text state, running over `esc s` lands where the UTF-8
  automaton lands over `s` (refused maps to `15`).
* `strScan_iff`: for every run of bytes, the automaton ends in state `0` from state `0` iff the
  run is `esc s` of a UTF-8 string `s`; `strScan_iff_strBody` says the same with `strBody`.
* `strScanTable`: the `16 × 256` transition table, row `s · 256 + b`, as the public
  table a circuit certifies its arena copy against. -/

namespace PanZk.WitnessedCall

set_option autoImplicit false

/-- One byte of the string-body automaton. -/
def strScanStep (s b : Nat) : Nat :=
  if s ≤ 7 then
    if s = 0 ∧ b = 92 then 8
    else if s = 0 ∧ (b = 34 ∨ b < 32) then 15
    else if utf8Step s b = 8 then 15 else utf8Step s b
  else if s = 8 then
    if b = 34 ∨ b = 92 ∨ b = 98 ∨ b = 102 ∨ b = 110 ∨ b = 114 ∨ b = 116 then 0
    else if b = 117 then 9 else 15
  else if s = 9 then (if b = 48 then 10 else 15)
  else if s = 10 then (if b = 48 then 11 else 15)
  else if s = 11 then (if b = 48 then 12 else if b = 49 then 13 else 15)
  else if s = 12 then (if (48 ≤ b ∧ b ≤ 55) ∨ b = 98 ∨ b = 101 ∨ b = 102 then 0 else 15)
  else if s = 13 then (if (48 ≤ b ∧ b ≤ 57) ∨ (97 ≤ b ∧ b ≤ 102) then 0 else 15)
  else if s = 14 then (if 32 ≤ b ∧ b ≤ 126 then 14 else 15)
  else 15

/-- The automaton over a run of bytes. -/
def strScanRun (s : Nat) (b : Bytes) : Nat := b.foldl strScanStep s

@[simp] theorem strScanRun_nil (s : Nat) : strScanRun s [] = s := rfl
@[simp] theorem strScanRun_cons (s x : Nat) (b : Bytes) :
    strScanRun s (x :: b) = strScanRun (strScanStep s x) b := rfl
theorem strScanRun_append (s : Nat) (a b : Bytes) :
    strScanRun s (a ++ b) = strScanRun (strScanRun s a) b := by
  simp [strScanRun, List.foldl_append]

theorem strScanStep_15 (b : Nat) : strScanStep 15 b = 15 := by simp [strScanStep]

theorem strScanRun_15 (b : Bytes) : strScanRun 15 b = 15 := by
  induction b with
  | nil => rfl
  | cons x b ih => rw [strScanRun_cons, strScanStep_15, ih]

/-- A UTF-8 automaton state as a plain-text state of the scanner (refused is `15`). -/
def plainState (u : Nat) : Nat := if u = 8 then 15 else u

theorem utf8Step_le (u b : Nat) : utf8Step u b ≤ 8 := by
  unfold utf8Step; split <;> (try split) <;> (repeat' split) <;> omega

/-- Per byte: from a plain-text state, the escaped form of a byte moves the scanner as the byte
moves the UTF-8 automaton. Checked on every state and byte. -/
theorem strScanRun_escByte_fin :
    ∀ u < 9, ∀ d < 256, strScanRun (plainState u) (escByte d) = plainState (utf8Step u d) := by
  decide +kernel

theorem utf8Run_le (u : Nat) (hu : u ≤ 8) (s : Bytes) : utf8Run u s ≤ 8 := by
  cases s with
  | nil => simpa [utf8Run] using hu
  | cons x s =>
    induction s generalizing x u with
    | nil => simpa [utf8Run] using utf8Step_le u x
    | cons y s ih =>
      have := ih (utf8Step u x) (utf8Step_le u x) y
      simpa [utf8Run] using this

/-- **Escaping keeps the scanner on the UTF-8 automaton.** -/
theorem strScanRun_esc (u : Nat) (hu : u ≤ 8) (s : Bytes) (hs : ByteRange s) :
    strScanRun (plainState u) (esc s) = plainState (utf8Run u s) := by
  induction s generalizing u with
  | nil => rfl
  | cons d s ih =>
    have hd : d < 256 := hs d (by simp)
    rw [esc_cons, strScanRun_append, strScanRun_escByte_fin u (by omega) d hd]
    have := ih (utf8Step u d) (utf8Step_le u d) (fun x hx => hs x (by simp [hx]))
    simpa [utf8Run] using this

/-! ## Soundness of the automaton -/

theorem strScanStep_plain_fin : ∀ u < 8, ∀ x < 256, strScanStep u x ≤ 7 →
    escByte x = [x] ∧ utf8Step u x = strScanStep u x := by decide +kernel

theorem strScanStep_plain_cases : ∀ u < 8, ∀ x < 256,
    strScanStep u x ≤ 7 ∨ (strScanStep u x = 8 ∧ u = 0 ∧ x = 92) ∨ strScanStep u x = 15 := by
  decide +kernel

/-- The byte a short escape `\c` stands for. -/
def shortDecode (c : Nat) : Nat := ((escDecode [c]).map Prod.fst).getD 0

/-- The byte `\u00XY` stands for, from `Y` (after `\u000` or `\u001`). -/
def hexLow (y : Nat) : Nat := (hexVal y).getD 0

theorem strScan_short_fin : ∀ c < 256, strScanStep 8 c = 0 →
    escByte (shortDecode c) = [92, c] ∧ shortDecode c < 128 := by decide +kernel
theorem strScan_bs_cases : ∀ c < 256, strScanStep 8 c = 0 ∨ (strScanStep 8 c = 9 ∧ c = 117) ∨
    strScanStep 8 c = 15 := by decide +kernel
theorem strScan_9 : ∀ c < 256, (strScanStep 9 c = 10 ∧ c = 48) ∨ strScanStep 9 c = 15 := by
  decide +kernel
theorem strScan_10 : ∀ c < 256, (strScanStep 10 c = 11 ∧ c = 48) ∨ strScanStep 10 c = 15 := by
  decide +kernel
theorem strScan_11 : ∀ c < 256, (strScanStep 11 c = 12 ∧ c = 48) ∨
    (strScanStep 11 c = 13 ∧ c = 49) ∨ strScanStep 11 c = 15 := by decide +kernel
theorem strScan_12 : ∀ c < 256, strScanStep 12 c = 0 →
    escByte (hexLow c) = [92, 117, 48, 48, 48, c] ∧ hexLow c < 128 := by decide +kernel
theorem strScan_12_cases : ∀ c < 256, strScanStep 12 c = 0 ∨ strScanStep 12 c = 15 := by
  decide +kernel
theorem strScan_13 : ∀ c < 256, strScanStep 13 c = 0 →
    escByte (16 + hexLow c) = [92, 117, 48, 48, 49, c] ∧ 16 + hexLow c < 128 := by decide +kernel
theorem strScan_13_cases : ∀ c < 256, strScanStep 13 c = 0 ∨ strScanStep 13 c = 15 := by
  decide +kernel

/-- After a backslash, a run the scanner accepts starts with a whole canonical escape. -/
theorem strScan_escape (rest : Bytes) (hr : ByteRange rest) (h : strScanRun 8 rest = 0) :
    ∃ d tl r', escByte d = 92 :: tl ∧ d < 128 ∧ rest = tl ++ r' ∧ strScanRun 0 r' = 0 := by
  have h15 : ∀ (r : Bytes), strScanRun 15 r ≠ 0 := fun r => by rw [strScanRun_15]; decide
  match rest, hr, h with
  | [], _, h => simp at h
  | c1 :: r1, hr, h =>
    have hc1 : c1 < 256 := hr c1 (by simp)
    rw [strScanRun_cons] at h
    rcases strScan_bs_cases c1 hc1 with h0 | ⟨h9, rfl⟩ | h15'
    · obtain ⟨he, hlt⟩ := strScan_short_fin c1 hc1 h0
      exact ⟨shortDecode c1, [c1], r1, he, hlt, rfl, by rwa [h0] at h⟩
    · rw [h9] at h
      match r1, h with
      | [], h => simp at h
      | c2 :: r2, h =>
        have hc2 : c2 < 256 := hr c2 (by simp)
        rw [strScanRun_cons] at h
        obtain ⟨h10, rfl⟩ : strScanStep 9 c2 = 10 ∧ c2 = 48 := by
          rcases strScan_9 c2 hc2 with h'' | h'
          · exact h''
          · rw [h'] at h; exact absurd h (h15 _)
        rw [h10] at h
        match r2, h with
        | [], h => simp at h
        | c3 :: r3, h =>
          have hc3 : c3 < 256 := hr c3 (by simp)
          rw [strScanRun_cons] at h
          obtain ⟨h11, rfl⟩ : strScanStep 10 c3 = 11 ∧ c3 = 48 := by
            rcases strScan_10 c3 hc3 with h'' | h'
            · exact h''
            · rw [h'] at h; exact absurd h (h15 _)
          rw [h11] at h
          match r3, h with
          | [], h => simp at h
          | c4 :: r4, h =>
            have hc4 : c4 < 256 := hr c4 (by simp)
            rw [strScanRun_cons] at h
            rcases strScan_11 c4 hc4 with ⟨h12, rfl⟩ | ⟨h13, rfl⟩ | h'
            · rw [h12] at h
              match r4, h with
              | [], h => simp at h
              | c5 :: r5, h =>
                have hc5 : c5 < 256 := hr c5 (by simp)
                rw [strScanRun_cons] at h
                rcases strScan_12_cases c5 hc5 with hz | hz
                · rw [hz] at h
                  obtain ⟨he, hlt⟩ := strScan_12 c5 hc5 hz
                  exact ⟨hexLow c5, [117, 48, 48, 48, c5], r5, he, hlt, rfl, h⟩
                · rw [hz] at h; exact absurd h (h15 _)
            · rw [h13] at h
              match r4, h with
              | [], h => simp at h
              | c5 :: r5, h =>
                have hc5 : c5 < 256 := hr c5 (by simp)
                rw [strScanRun_cons] at h
                rcases strScan_13_cases c5 hc5 with hz | hz
                · rw [hz] at h
                  obtain ⟨he, hlt⟩ := strScan_13 c5 hc5 hz
                  exact ⟨16 + hexLow c5, [117, 48, 48, 49, c5], r5, he, hlt, rfl, h⟩
                · rw [hz] at h; exact absurd h (h15 _)
            · rw [h'] at h; exact absurd h (h15 _)
    · rw [h15'] at h; exact absurd h (h15 _)

theorem utf8Step_ascii_zero (d : Nat) (hd : d < 128) : utf8Step 0 d = 0 := by
  simp [utf8Step, hd]

theorem strScan_sound_aux : ∀ (n : Nat) (b : Bytes), b.length ≤ n → ByteRange b →
    ∀ u < 8, strScanRun u b = 0 → ∃ s, b = esc s ∧ utf8Run u s = 0
  | _, [], _, _, u, _, h => ⟨[], rfl, by simpa [utf8Run] using h⟩
  | 0, _ :: _, hl, _, _, _, _ => by simp at hl
  | n + 1, x :: rest, hl, hb, u, hu, h => by
    have hx : x < 256 := hb x (by simp)
    have hrest : ByteRange rest := fun y hy => hb y (by simp [hy])
    rw [strScanRun_cons] at h
    rcases strScanStep_plain_cases u hu x hx with hp | ⟨h8, rfl, rfl⟩ | h15
    · obtain ⟨he, hu'⟩ := strScanStep_plain_fin u hu x hx hp
      obtain ⟨s, rfl, hs⟩ := strScan_sound_aux n rest (by simp at hl; omega) hrest _ (by omega) h
      refine ⟨x :: s, by rw [esc_cons, he]; rfl, ?_⟩
      simpa [utf8Run, hu'] using hs
    · rw [h8] at h
      obtain ⟨d, tl, r', he, hd, rfl, hr'⟩ := strScan_escape rest hrest h
      have hlen : r'.length ≤ n := by simp at hl; omega
      obtain ⟨s, rfl, hs⟩ := strScan_sound_aux n r' hlen (fun y hy => hrest y (by simp [hy])) 0
        (by decide) hr'
      refine ⟨d :: s, by rw [esc_cons, he]; rfl, ?_⟩
      simpa [utf8Run, utf8Step_ascii_zero d hd] using hs
    · rw [h15, strScanRun_15] at h; exact absurd h (by decide)

theorem byteRange_of_esc (s : Bytes) (h : ByteRange (esc s)) : ByteRange s := by
  intro x hx
  by_cases hsp : x = 92 ∨ x = 34 ∨ x < 32
  · omega
  · have he : escByte x = [x] := by
      unfold escByte
      simp only [show x ≠ 34 by omega, show x ≠ 92 by omega, show x ≠ 8 by omega,
        show x ≠ 9 by omega, show x ≠ 10 by omega, show x ≠ 12 by omega, show x ≠ 13 by omega,
        show ¬ x < 32 by omega, ite_false]
    apply h
    simp only [esc, List.mem_flatMap]
    exact ⟨x, hx, by simp [he]⟩

/-- **The string-body automaton decides canonical escaping and UTF-8.** For every run of bytes,
the scanner goes from state `0` to state `0` iff the run is the escaped form of a UTF-8 string. -/
theorem strScan_iff (b : Bytes) (hb : ByteRange b) :
    strScanRun 0 b = 0 ↔ ∃ s, b = esc s ∧ Utf8 s := by
  constructor
  · intro h
    obtain ⟨s, hs, hu⟩ := strScan_sound_aux b.length b (Nat.le_refl _) hb 0 (by decide) h
    exact ⟨s, hs, hu⟩
  · rintro ⟨s, rfl, hu⟩
    have hs : ByteRange s := byteRange_of_esc s hb
    have := strScanRun_esc 0 (by decide) s hs
    unfold Utf8 at hu
    simpa [plainState, hu] using this

/-- `strScan_iff` in the terms of the string scanner: the run followed by a closing quote reads
as a UTF-8 string with nothing after the quote. -/
theorem strScan_iff_strBody (b : Bytes) (hb : ByteRange b) :
    strScanRun 0 b = 0 ↔ ∃ s, strBody (b ++ [34]) = some (s, []) ∧ Utf8 s := by
  rw [strScan_iff b hb]
  constructor
  · rintro ⟨s, rfl, hu⟩; exact ⟨s, strBody_esc s [], hu⟩
  · rintro ⟨s, hs, hu⟩
    have := esc_of_strBody _ hs
    exact ⟨s, List.append_cancel_right this, hu⟩

/-! ## Header values -/

/-- **The header-value automaton.** From state `14`, the scanner stays in `14` exactly on runs of
printable ASCII and space, the values `HeaderSafe` allows in a request header. -/
theorem strScan_header_iff (b : Bytes) : strScanRun 14 b = 14 ↔ (∀ x ∈ b, 32 ≤ x ∧ x ≤ 126) := by
  induction b with
  | nil => simp
  | cons x b ih =>
    rw [strScanRun_cons]
    by_cases hx : 32 ≤ x ∧ x ≤ 126
    · have : strScanStep 14 x = 14 := by simp [strScanStep, hx]
      rw [this, ih]; simp [hx]
    · have : strScanStep 14 x = 15 := by simp [strScanStep, hx]
      rw [this, strScanRun_15]; simp [hx]

/-! ## The transition table -/

/-- Row `s · 256 + b` of the table is `[strScanStep s b]`: the public table a circuit certifies
its arena copy of the automaton against. -/
def strScanTable : List (List (BitVec 64)) :=
  (List.range 4096).map fun i => [BitVec.ofNat 64 (strScanStep (i / 256) (i % 256))]

theorem strScanStep_lt (s b : Nat) : strScanStep s b < 16 := by
  have := utf8Step_le s b
  unfold strScanStep; repeat' split
  all_goals omega

/-! ## Examples -/

/-- A value with a quote, a backslash, a newline, a control byte and two-byte UTF-8 text. -/
example : strScanRun 0 (esc [104, 34, 92, 10, 1, 195, 169]) = 0 := by decide
/-- `\/` is not a canonical escape. -/
example : strScanRun 0 [92, 47] = 15 := by decide
/-- Uppercase hex in `\u001F` is not canonical. -/
example : strScanRun 0 [92, 117, 48, 48, 49, 70] = 15 := by decide
/-- `\u0008` has the short form `\b`. -/
example : strScanRun 0 [92, 117, 48, 48, 48, 56] = 15 := by decide
/-- A raw newline is refused; so is a lone continuation byte. -/
example : strScanRun 0 [10] = 15 ∧ strScanRun 0 [128] = 15 := by decide
/-- A run ending inside a multi-byte character, or inside an escape, ends outside state `0`. -/
example : strScanRun 0 [195] = 1 ∧ strScanRun 0 [92, 117, 48] = 10 := by decide

end PanZk.WitnessedCall

#assert_std_axioms PanZk.WitnessedCall.strScan_iff PanZk.WitnessedCall.strScan_iff_strBody
  PanZk.WitnessedCall.strScan_header_iff
  PanZk.WitnessedCall.strScanRun_esc PanZk.WitnessedCall.strScanStep_lt
