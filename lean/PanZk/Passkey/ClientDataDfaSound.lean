import PanZk.Passkey.ClientDataDfaMachine

/-! # Soundness of the clientDataJSON automaton

A run of `stepS true` that ends in `done` reads a JSON text the way `Json.parse` does. The lemmas
follow the parser: each says that if the automaton gets from the state where some part of the
grammar starts to `done`, then the parser's function for that part succeeds on the same bytes,
with fuel to spare, and leaves the bytes on which the automaton continues from the state after
that part. -/

namespace PanZk.Passkey.ClientDataDfa

open Json

set_option autoImplicit false

/-! ## Runs -/

/-- The automaton (with reserved-key matching) gets from `s` to `done` on `bs`. -/
def Reach (s : St) (bs : List UInt8) : Prop := runS true s bs = .done

theorem runS_cons (t : Bool) (s : St) (b : UInt8) (bs : List UInt8) :
    runS t s (b :: bs) = runS t (stepS t s b) bs := rfl

theorem runS_append (t : Bool) (s : St) (xs ys : List UInt8) :
    runS t s (xs ++ ys) = runS t (runS t s xs) ys := by
  simp [runS, List.foldl_append]

theorem reach_cons {s : St} {b : UInt8} {bs : List UInt8} :
    Reach s (b :: bs) ↔ Reach (stepS true s b) bs := Iff.rfl

theorem runS_dead (t : Bool) (bs : List UInt8) : runS t .dead bs = .dead := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [runS_cons]; exact ih

theorem not_reach_dead (bs : List UInt8) : ¬ Reach .dead bs := by
  simp [Reach, runS_dead]

theorem runS_pad (t : Bool) (bs : List UInt8) : runS t .pad bs = .pad ∨ runS t .pad bs = .dead := by
  induction bs with
  | nil => exact .inl rfl
  | cons b bs ih =>
    rw [runS_cons]
    by_cases h : b = 0
    · simpa [stepS, h] using ih
    · simp [stepS, h, runS_dead]

theorem not_reach_pad (bs : List UInt8) : ¬ Reach .pad bs := by
  intro h
  rcases runS_pad true bs with h' | h' <;> rw [Reach, h'] at h <;> cases h

theorem reach_nil {s : St} : Reach s [] ↔ s = .done := Iff.rfl

/-- From `done`, only whitespace leads back to `done`. -/
theorem reach_done {bs : List UInt8} (h : Reach .done bs) : skipWs bs = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [reach_cons] at h
    by_cases hw : isWs b = true
    · simp only [stepS, hw, ite_true] at h
      simp [skipWs, hw, ih h]
    · simp only [stepS, hw] at h
      by_cases h0 : b = 0
      · simp [h0] at h; exact absurd h (not_reach_pad _)
      · simp [h0] at h; exact absurd h (not_reach_dead _)

/-- A state that loops on whitespace reads `bs` as it reads `skipWs bs`. -/
theorem runS_skipWs (t : Bool) (s : St) (hs : ∀ b, isWs b = true → stepS t s b = s)
    (bs : List UInt8) : runS t s bs = runS t s (skipWs bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases hw : isWs b = true
    · rw [runS_cons, hs b hw, ih]; simp [skipWs, hw]
    · simp [skipWs, hw]

theorem skipWs_length_le (bs : List UInt8) : (skipWs bs).length ≤ bs.length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    by_cases hw : isWs b = true
    · simp only [skipWs, hw, ite_true, List.length_cons]; omega
    · simp [skipWs, hw]

theorem skipWs_head {bs : List UInt8} {b : UInt8} {r : List UInt8} (h : skipWs bs = b :: r) :
    isWs b = false := by
  induction bs with
  | nil => simp [skipWs] at h
  | cons x xs ih =>
    by_cases hw : isWs x = true
    · simp only [skipWs, hw, ite_true] at h; exact ih h
    · simp only [skipWs, hw] at h; simp at h; rw [← h.1]; simpa using hw

theorem skipWs_of_not_ws {b : UInt8} {r : List UInt8} (h : isWs b = false) :
    skipWs (b :: r) = b :: r := by simp [skipWs, h]

/-! ## Strings -/
set_option linter.unusedSimpArgs false
/-- Bytes to numbers: every comparison of `UInt8`s as one of their `toNat`s. -/
macro "u8norm" loc:(ppSpace Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [beq_iff_eq, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, UInt8.reduceToNat,
    Bool.not_eq_true] $(loc)?)

macro "utf8fin" : tactic => `(tactic| (
  simp only [utf8Char, isTail]
  u8norm
  simp (disch := omega) only [ite_true, ite_false, ite_eq_left, ite_eq_right]
  try u8norm
  try simp (disch := omega) only [ite_true, ite_false, ite_eq_left, ite_eq_right]
  try simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  try omega))

theorem not_reach_str_nil {c : SC} {l : Lx} : ¬ Reach (.str c l) [] := by simp [Reach, runS]

theorem reach_str_step {c : SC} {l : Lx} {b : UInt8} {t : List UInt8} (h : Reach (.str c l) (b :: t)) :
    ∃ l', lex l b = .go l' ∧ Reach (.str c l') t ∨ lex l b = .close ∧ Reach (afterStr c) t := by
  rw [reach_cons] at h
  simp only [stepS, strStep] at h
  split at h
  · next l' hl => exact ⟨l', .inl ⟨hl, h⟩⟩
  · next hl => exact ⟨.normal, .inr ⟨hl, h⟩⟩
  · exact absurd h (not_reach_dead _)

/-- A sub-state of the lexer inside a UTF-8 character: the tail bytes it still needs. -/
theorem reach_tail {c : SC} {l : Lx} {t : List UInt8} (hl : l = .t1 ∨ l = .t2 ∨ l = .t3 ∨ l = .e0 ∨ l = .ed ∨ l = .f0 ∨ l = .f4)
    (h : Reach (.str c l) t) : ∃ b1 t1, t = b1 :: t1 ∧ 128 ≤ b1.toNat ∧ b1.toNat ≤ 191 ∧
      (l = .t1 → Reach (.str c .normal) t1) ∧
      (l = .t2 → Reach (.str c .t1) t1) ∧
      (l = .t3 → Reach (.str c .t2) t1) ∧
      (l = .e0 → 160 ≤ b1.toNat ∧ Reach (.str c .t1) t1) ∧
      (l = .ed → b1.toNat ≤ 159 ∧ Reach (.str c .t1) t1) ∧
      (l = .f0 → 144 ≤ b1.toNat ∧ Reach (.str c .t2) t1) ∧
      (l = .f4 → b1.toNat ≤ 143 ∧ Reach (.str c .t2) t1) := by
  cases t with
  | nil => exact absurd h not_reach_str_nil
  | cons b1 t1 =>
    refine ⟨b1, t1, rfl, ?_⟩
    obtain ⟨l', ⟨hlex, hr⟩ | ⟨hlex, _⟩⟩ := reach_str_step h
    all_goals
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [lex, isTail, beq_iff_eq, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, UInt8.reduceToNat] at hlex <;>
      split at hlex <;> simp_all <;> subst_vars <;> simp_all <;> omega


theorem lexNormal_close {b : UInt8} (h : lexNormal b = .close) : b = 0x22 := by
  revert h
  unfold lexNormal
  by_cases hq : b = 0x22
  · intro; exact hq
  · have : (b == 0x22) = false := by simpa using hq
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals intro h; cases h

theorem utf8_sound {c : SC} {b : UInt8} {t : List UInt8} (hb : 128 ≤ b.toNat)
    (h : Reach (.str c .normal) (b :: t)) :
    ∃ cp t', utf8Char (b :: t) = some (cp, t') ∧ 128 ≤ cp ∧ t'.length < t.length + 1 ∧
      Reach (.str c .normal) t' := by
  obtain ⟨l', ⟨hlex, hr⟩ | ⟨hlex, _⟩⟩ := reach_str_step h
  · change lexNormal b = .go l' at hlex
    unfold lexNormal at hlex
    u8norm at hlex
    have hb' := UInt8.toNat_lt b
    repeat' split at hlex
    all_goals first
      | omega
      | (cases hlex; done)
      | skip
    all_goals (cases hlex)
    · obtain ⟨b1, t1, rfl, h1lo, h1hi, i1, -⟩ := reach_tail (by simp) hr
      refine ⟨(b.toNat - 192) * 64 + (b1.toNat - 128), t1, ?_, by omega,
        by simp only [List.length_cons]; omega, i1 rfl⟩
      utf8fin
    · obtain ⟨b1, t1, rfl, h1lo, h1hi, -, -, -, i1, -⟩ := reach_tail (by simp) hr
      obtain ⟨h1, i1⟩ := i1 rfl
      obtain ⟨b2, t2, rfl, h2lo, h2hi, j1, -⟩ := reach_tail (by simp) i1
      refine ⟨(0 * 64 + (b1.toNat - 128)) * 64 + (b2.toNat - 128), t2, ?_, by omega,
        by simp only [List.length_cons]; omega, j1 rfl⟩
      utf8fin
    · obtain ⟨b1, t1, rfl, h1lo, h1hi, -, i1, -⟩ := reach_tail (by simp) hr
      obtain ⟨b2, t2, rfl, h2lo, h2hi, j1, -⟩ := reach_tail (by simp) (i1 rfl)
      refine ⟨((b.toNat - 224) * 64 + (b1.toNat - 128)) * 64 + (b2.toNat - 128), t2, ?_, by omega,
        by simp only [List.length_cons]; omega, j1 rfl⟩
      utf8fin
    · obtain ⟨b1, t1, rfl, h1lo, h1hi, -, -, -, -, i1, -⟩ := reach_tail (by simp) hr
      obtain ⟨h1, i1⟩ := i1 rfl
      obtain ⟨b2, t2, rfl, h2lo, h2hi, j1, -⟩ := reach_tail (by simp) i1
      refine ⟨(13 * 64 + (b1.toNat - 128)) * 64 + (b2.toNat - 128), t2, ?_, by omega,
        by simp only [List.length_cons]; omega, j1 rfl⟩
      utf8fin
    · obtain ⟨b1, t1, rfl, h1lo, h1hi, -, -, -, -, -, i1, -⟩ := reach_tail (by simp) hr
      obtain ⟨h1, i1⟩ := i1 rfl
      obtain ⟨b2, t2, rfl, h2lo, h2hi, -, j1, -⟩ := reach_tail (by simp) i1
      obtain ⟨b3, t3, rfl, h3lo, h3hi, k1, -⟩ := reach_tail (by simp) (j1 rfl)
      refine ⟨((0 * 64 + (b1.toNat - 128)) * 64 + (b2.toNat - 128)) * 64 + (b3.toNat - 128), t3,
        ?_, by omega, by simp only [List.length_cons]; omega, k1 rfl⟩
      utf8fin
    · obtain ⟨b1, t1, rfl, h1lo, h1hi, -, -, i1, -⟩ := reach_tail (by simp) hr
      obtain ⟨b2, t2, rfl, h2lo, h2hi, -, j1, -⟩ := reach_tail (by simp) (i1 rfl)
      obtain ⟨b3, t3, rfl, h3lo, h3hi, k1, -⟩ := reach_tail (by simp) (j1 rfl)
      refine ⟨(((b.toNat - 240) * 64 + (b1.toNat - 128)) * 64 + (b2.toNat - 128)) * 64 +
        (b3.toNat - 128), t3, ?_, by omega, by simp only [List.length_cons]; omega, k1 rfl⟩
      utf8fin
    · obtain ⟨b1, t1, rfl, h1lo, h1hi, -, -, -, -, -, -, i1⟩ := reach_tail (by simp) hr
      obtain ⟨h1, i1⟩ := i1 rfl
      obtain ⟨b2, t2, rfl, h2lo, h2hi, -, j1, -⟩ := reach_tail (by simp) i1
      obtain ⟨b3, t3, rfl, h3lo, h3hi, k1, -⟩ := reach_tail (by simp) (j1 rfl)
      refine ⟨((4 * 64 + (b1.toNat - 128)) * 64 + (b2.toNat - 128)) * 64 + (b3.toNat - 128), t3,
        ?_, by omega, by simp only [List.length_cons]; omega, k1 rfl⟩
      utf8fin
  · have := lexNormal_close hlex
    subst this
    simp at hb

theorem strBody_cons_char {f : Nat} {b : UInt8} {t r' r : List UInt8} {c : Nat} {us : List Nat}
    (hq : b ≠ 0x22) (hs : b ≠ 0x5C) (hc : ¬ b < 0x20) (hu : utf8Char (b :: t) = some (c, r'))
    (h : strBody f r' = some (us, r)) : strBody (f + 1) (b :: t) = some (utf16 c ++ us, r) := by
  simp [strBody, hq, hs, hc, hu, h]

theorem utf8Char_ascii {b : UInt8} {t : List UInt8} (h : b.toNat < 128) :
    utf8Char (b :: t) = some (b.toNat, t) := by
  simp only [utf8Char]; u8norm; simp [h]

/-- One character of a string body (not the closing quote): the units it contributes, and the
lexer back between characters after it. -/
theorem char_step {c : SC} {b : UInt8} {t : List UInt8} (h : Reach (.str c .normal) (b :: t))
    (hq : b ≠ 0x22) :
    ∃ us0 t', (∀ f us r, strBody f t' = some (us, r) → strBody (f + 1) (b :: t) = some (us0 ++ us, r)) ∧
      t'.length < t.length + 1 ∧ Reach (.str c .normal) t' ∧
      (b ≠ 0x5C → ∃ u0 rest, us0 = u0 :: rest ∧ (b.toNat < 128 → u0 = b.toNat) ∧
        (128 ≤ b.toNat → 128 ≤ u0)) := by
  by_cases hs : b = 0x5C
  · subst hs
    obtain ⟨l', ⟨hlex, hr⟩ | ⟨hlex, _⟩⟩ := reach_str_step h
    · change lexNormal 0x5C = .go l' at hlex
      simp [lexNormal] at hlex
      subst hlex
      cases t with
      | nil => exact absurd hr not_reach_str_nil
      | cons e t =>
        obtain ⟨l2, ⟨hlex2, hr2⟩ | ⟨hlex2, _⟩⟩ := reach_str_step hr
        · simp only [lex] at hlex2
          cases hse : shortEscape e with
          | some u =>
            simp [hse] at hlex2; subst hlex2
            refine ⟨[u], t, fun f us r hb => ?_, by simp only [List.length_cons]; omega, hr2, fun h => absurd rfl h⟩
            simp [strBody, hse, hb]
          | none =>
            simp only [hse, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlex2
            by_cases hu : e = 0x75
            · subst hu
              simp at hlex2; subst hlex2
              -- four hex digits
              have hex : ∀ (l l' : Lx) (x : UInt8) (y : List UInt8),
                  (l = .u4 ∧ l' = .u3 ∨ l = .u3 ∧ l' = .u2 ∨ l = .u2 ∧ l' = .u1 ∨ l = .u1 ∧ l' = .normal) →
                  Reach (.str c l) (x :: y) → ∃ v, hexVal x = some v ∧ Reach (.str c l') y := by
                intro l l' x y hl hx
                obtain ⟨l3, ⟨hl3, hr3⟩ | ⟨hl3, _⟩⟩ := reach_str_step hx
                all_goals rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  simp only [lex] at hl3 <;>
                  cases hv : hexVal x <;> simp [hv] at hl3
                all_goals first | (subst hl3; exact ⟨_, rfl, hr3⟩) | skip
              cases t with
              | nil => exact absurd hr2 not_reach_str_nil
              | cons h0 t =>
              obtain ⟨a, ha, hr3⟩ := hex _ _ _ _ (.inl ⟨rfl, rfl⟩) hr2
              cases t with
              | nil => exact absurd hr3 not_reach_str_nil
              | cons h1 t =>
              obtain ⟨b', hb', hr4⟩ := hex _ _ _ _ (.inr (.inl ⟨rfl, rfl⟩)) hr3
              cases t with
              | nil => exact absurd hr4 not_reach_str_nil
              | cons h2 t =>
              obtain ⟨c', hc', hr5⟩ := hex _ _ _ _ (.inr (.inr (.inl ⟨rfl, rfl⟩))) hr4
              cases t with
              | nil => exact absurd hr5 not_reach_str_nil
              | cons h3 t =>
              obtain ⟨d, hd, hr6⟩ := hex _ _ _ _ (.inr (.inr (.inr ⟨rfl, rfl⟩))) hr5
              refine ⟨[((a * 16 + b') * 16 + c') * 16 + d], t, fun f us r hb => ?_,
                by simp only [List.length_cons]; omega, hr6, fun h => absurd rfl h⟩
              simp [strBody, hse, ha, hb', hc', hd, hb]
            · simp [hu] at hlex2
        · simp only [lex] at hlex2
          split at hlex2 <;> (try split at hlex2) <;> cases hlex2
    · simp [lex, lexNormal] at hlex
  · by_cases hc : b.toNat < 32
    · exfalso
      obtain ⟨l', ⟨hlex, hr⟩ | ⟨hlex, _⟩⟩ := reach_str_step h
      · change lexNormal b = .go l' at hlex
        unfold lexNormal at hlex; u8norm at hlex
        repeat' split at hlex
        all_goals first | omega | cases hlex
      · exact hq (lexNormal_close hlex)
    have hc' : ¬ b < 0x20 := by u8norm; omega
    by_cases ha : b.toNat < 128
    · obtain ⟨l', ⟨hlex, hr⟩ | ⟨hlex, _⟩⟩ := reach_str_step h
      · change lexNormal b = .go l' at hlex
        have hq' : ¬ b.toNat = 34 := fun e => hq (UInt8.toNat_inj.mp e)
        have hs' : ¬ b.toNat = 92 := fun e => hs (UInt8.toNat_inj.mp e)
        unfold lexNormal at hlex; u8norm at hlex
        simp only [hq', hs', hc, ha, ↓reduceIte] at hlex
        cases hlex
        refine ⟨[b.toNat], t, fun f us r hb => ?_, by simp, hr, fun _ => ⟨_, _, rfl, fun _ => rfl,
          fun h => absurd h (by omega)⟩⟩
        have := strBody_cons_char (f := f) hq hs hc' (utf8Char_ascii ha) hb
        simpa [utf16, show b.toNat < 65536 by omega] using this
      · exact absurd (lexNormal_close hlex) hq
    · obtain ⟨cp, t', hu, hcp, hlen, hr⟩ := utf8_sound (by omega) h
      refine ⟨utf16 cp, t', fun f us r hb => strBody_cons_char hq hs hc' hu hb, hlen, hr,
        fun _ => ?_⟩
      unfold utf16
      split
      · exact ⟨_, _, rfl, fun h => absurd h ha, fun _ => hcp⟩
      · exact ⟨_, _, rfl, fun h => absurd h ha, fun _ => by omega⟩

/-- **The string lexer reads a string body as `strBody` does.** -/
theorem str_sound (c : SC) : ∀ (bs : List UInt8), Reach (.str c .normal) bs →
    ∃ us r, (∀ f, bs.length ≤ f + r.length → strBody f bs = some (us, r)) ∧ r.length < bs.length ∧
      Reach (afterStr c) r
  | [], h => absurd h not_reach_str_nil
  | b :: t, h => by
    by_cases hq : b = 0x22
    · subst hq
      obtain ⟨l', ⟨hlex, _⟩ | ⟨_, hr⟩⟩ := reach_str_step h
      · simp [lex, lexNormal] at hlex
      · refine ⟨[], t, fun f hf => ?_, by simp, hr⟩
        obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
        simp [strBody]
    · obtain ⟨us0, t', hstep, hlen, hr, -⟩ := char_step h hq
      obtain ⟨us, r, hb, hrl, hra⟩ := str_sound c t' hr
      refine ⟨us0 ++ us, r, fun f hf => ?_, by simp only [List.length_cons]; omega, hra⟩
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
      exact hstep f us r (hb f (by simp at hf; omega))
termination_by bs => bs.length
decreasing_by simp only [List.length_cons]; omega


/-! ## Top-level keys -/

theorem trieNodes_length : trieNodes.length = 38 := by decide +kernel

theorem trieNodes_letters : ∀ q ∈ trieNodes, ∀ x ∈ q, 0x41 ≤ x.toNat ∧ x.toNat ≤ 0x7A := by decide +kernel

theorem trieNodes_closed : ∀ w ∈ reservedKeys, ∀ k ≤ w.length, w.take k ∈ trieNodes := by decide +kernel

theorem reservedKeys_ascii : ∀ w ∈ reservedKeys, ∀ x ∈ w, x.toNat < 128 := by decide +kernel

theorem getD_trieNodes_mem (i : Fin 38) : trieNodes.getD i.val [] ∈ trieNodes := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [trieNodes_length]; exact i.isLt)]
  exact List.getElem_mem _

theorem trieIdx_some {q : List UInt8} {j : Fin 38} (h : trieIdx q = some j) :
    trieNodes.getD j.val [] = q := by
  unfold trieIdx at h
  split at h
  · next j' hj =>
    split at h
    · cases h
      obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      simpa using hp
    · cases h
  · cases h

theorem trieIdx_none {q : List UInt8} (h : trieIdx q = none) : q ∉ trieNodes := by
  unfold trieIdx at h
  split at h
  · next j' hj =>
    split at h
    · cases h
    · next hge =>
      obtain ⟨hlt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
      rw [trieNodes_length] at hlt
      exact absurd hlt hge
  · next hj =>
    intro hq
    have := List.findIdx?_eq_none_iff.mp hj q hq
    simp at this

theorem map_toNat_inj {p q : List UInt8} (h : p.map UInt8.toNat = q.map UInt8.toNat) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons x xs ih =>
    cases q with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [UInt8.toNat_inj.mp h.1, ih h.2]

/-- The key `k` is none of the reserved names. -/
def KeyOk (k : List Nat) : Prop := ∀ w ∈ reservedKeys, k ≠ w.map UInt8.toNat

theorem not_reach_trie_nil {i : Fin 38} : ¬ Reach (.trie i) [] := by simp [Reach, runS]

/-- **A top-level key**: the matching of raw bytes against the reserved names reads a string
body as `strBody` does, and the key it reads is not reserved. -/
theorem trie_sound : ∀ (i : Fin 38) (bs : List UInt8), Reach (.trie i) bs →
    ∃ us r, (∀ f, bs.length ≤ f + r.length → strBody f bs = some (us, r)) ∧ r.length < bs.length ∧
      Reach .colon r ∧ KeyOk ((trieNodes.getD i.val []).map UInt8.toNat ++ us)
  | i, [], h => absurd h not_reach_trie_nil
  | i, b :: t, h => by
    rw [reach_cons] at h
    simp only [stepS, trieStep] at h
    generalize hp : trieNodes.getD i.val [] = p at h ⊢
    by_cases hq : b = 0x22
    · subst hq
      simp only [beq_self_eq_true, ↓reduceIte] at h
      split at h
      · exact absurd h (not_reach_dead _)
      · next hres =>
        refine ⟨[], t, fun f hf => ?_, by simp, h, fun w hw he => ?_⟩
        · obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
          simp [strBody]
        · rw [List.append_nil] at he
          exact hres (map_toNat_inj he ▸ hw)
    have hq' : (b == 0x22) = false := by simpa using hq
    simp only [hq', Bool.false_eq_true, ↓reduceIte] at h
    by_cases hs : b = 0x5C
    · subst hs; simp at h; exact absurd h (not_reach_dead _)
    have hs' : (b == 0x5C) = false := by simpa using hs
    simp only [hs', Bool.false_eq_true, ↓reduceIte] at h
    cases hj : trieIdx (p ++ [b]) with
    | some j =>
      rw [hj] at h
      have hpj := trieIdx_some hj
      obtain ⟨us, r, hb, hlen, hr, hk⟩ := trie_sound j t h
      have hlet := trieNodes_letters _ (hpj ▸ getD_trieNodes_mem j) b (by simp)
      refine ⟨b.toNat :: us, r, fun f hf => ?_, by simp only [List.length_cons]; omega, hr, ?_⟩
      · obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
        have := strBody_cons_char (f := f) hq hs (by u8norm; omega) (utf8Char_ascii (by omega))
          (hb f (by simp at hf; omega))
        simpa [utf16, show b.toNat < 65536 by omega] using this
      · rw [hpj] at hk
        simpa using hk
    | none =>
      rw [hj] at h
      have hnot := trieIdx_none hj
      have h' : Reach (.str .tlKey .normal) (b :: t) := h
      obtain ⟨us0, t', hstep, hlen, hr, hhead⟩ := char_step h' hq
      obtain ⟨u0, rest, rfl, hlo, hhi⟩ := hhead hs
      obtain ⟨us, r, hb, hrl, hra⟩ := str_sound .tlKey t' hr
      refine ⟨u0 :: rest ++ us, r, fun f hf => ?_, by simp only [List.length_cons]; omega, hra,
        fun w hw he => ?_⟩
      · obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
        exact hstep f us r (hb f (by simp at hf; omega))
      · -- the key would start with `p ++ [u0]`
        have hlenw : p.length + 1 ≤ w.length := by
          have := congrArg List.length he; simp at this; omega
        have htake : (w.take (p.length + 1)).map UInt8.toNat = p.map UInt8.toNat ++ [u0] := by
          rw [List.map_take, ← he, show p.length = (p.map UInt8.toNat).length by simp]
          first | rw [List.take_length_add_append] ; rfl | rw [List.take_append]; rfl | simp
        by_cases hb128 : b.toNat < 128
        · rw [hlo hb128] at htake
          have : w.take (p.length + 1) = p ++ [b] := map_toNat_inj (by simpa using htake)
          exact hnot (this ▸ trieNodes_closed w hw _ hlenw)
        · have hu0 : u0 ∈ w.map UInt8.toNat := by rw [← he]; simp
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu0
          have := reservedKeys_ascii w hw x hx
          have := hhi (by omega)
          omega
termination_by _ bs => bs.length
decreasing_by simp only [List.length_cons]; omega


/-! ## Numbers and literals -/

theorem digits_snd_length (r : List UInt8) : (digits r).2.length ≤ r.length := by
  induction r with
  | nil => simp [digits]
  | cons b r ih =>
    by_cases hd : isDigit b = true
    · simp only [digits, hd, ↓reduceIte, List.length_cons]; omega
    · simp [digits, hd]

theorem digits_snd_head {r y : List UInt8} {x : UInt8} (h : (digits r).2 = x :: y) :
    isDigit x = false := by
  induction r with
  | nil => simp [digits] at h
  | cons b r ih =>
    by_cases hd : isDigit b = true
    · simp only [digits, hd, ↓reduceIte] at h; exact ih h
    · simp only [digits, hd] at h; simp at h; rw [← h.1]; simpa using hd

theorem digits_cons_digit {d : UInt8} {r : List UInt8} (h : isDigit d = true) :
    digits (d :: r) = (d :: (digits r).1, (digits r).2) := by
  simp [digits, h]

theorem runS_digits (v : VC) (n : Nm) (hn : n = .int ∨ n = .frac ∨ n = .exp) (r : List UInt8) :
    runS true (.num v n) r = runS true (.num v n) (digits r).2 := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    by_cases hd : isDigit b = true
    · rw [runS_cons]
      have : stepS true (.num v n) b = .num v n := by
        rcases hn with rfl | rfl | rfl <;> simp [stepS, numStep, hd]
      rw [this, ih]; simp [digits, hd]
    · simp [digits, hd]

theorem reach_after_of_step {s : St} {v : VC} {x : UInt8} {y : List UInt8}
    (hs : stepS true s x = afterStep v x) (h : Reach s (x :: y)) : Reach (.after v) (x :: y) := by
  rw [reach_cons, hs] at h; exact h

theorem not_reach_num_nil {v : VC} {n : Nm} : ¬ Reach (.num v n) [] := by simp [Reach, runS]

theorem exp_sound {v : VC} {z : List UInt8} (h : Reach (.num v .exp) z) :
    Reach (.after v) (digits z).2 := by
  rw [Reach, runS_digits v .exp (by simp)] at h
  cases hz : (digits z).2 with
  | nil => rw [hz] at h; exact absurd h not_reach_num_nil
  | cons x y =>
    rw [hz] at h
    have hx := digits_snd_head hz
    exact reach_after_of_step (by simp [stepS, numStep, hx]) h

def expoS (r2 : List UInt8) : Option (List UInt8 × List UInt8) :=
  match r2 with
  | e :: r =>
    if e == 0x65 || e == 0x45 then
      let (sg, r') := match r with
        | 0x2B :: r'' => ([(0x2B : UInt8)], r'')
        | 0x2D :: r'' => ([(0x2D : UInt8)], r'')
        | _ => ([], r)
      match digits r' with
      | ([], _) => none
      | (d, r'') => some (e :: sg ++ d, r'')
    else some ([], r2)
  | [] => some ([], [])

def fracS (r1 : List UInt8) : Option (List UInt8 × List UInt8) :=
  match r1 with
  | 0x2E :: r => match digits r with
    | ([], _) => none
    | (d, r') => some (0x2E :: d, r')
  | _ => some ([], r1)

def intS (r0 : List UInt8) : Option (List UInt8 × List UInt8) :=
  match r0 with
  | 0x30 :: r => some ([0x30], r)
  | b :: r => if 0x31 ≤ b && b ≤ 0x39 then let (d, r') := digits r; some (b :: d, r') else none
  | [] => none

def signS (bs : List UInt8) : List UInt8 × List UInt8 :=
  match bs with
  | 0x2D :: r => ([(0x2D : UInt8)], r)
  | _ => ([], bs)

def numberS (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  let (sign, r0) := signS bs
  match intS r0 with
  | none => none
  | some (ip, r1) =>
    match fracS r1 with
    | none => none
    | some (fp, r2) => (expoS r2).map fun (ep, r3) => (sign ++ ip ++ fp ++ ep, r3)

theorem number_eq (bs : List UInt8) : number bs = numberS bs := rfl

theorem expo_sound {v : VC} {n : Nm} {r2 : List UInt8} (h : Reach (.num v n) r2)
    (hexit : ∀ x y, r2 = x :: y → isExpMark x = false → stepS true (.num v n) x = afterStep v x)
    (hmark : ∀ x y, r2 = x :: y → isExpMark x = true → stepS true (.num v n) x = .num v .e) :
    ∃ ep r3, expoS r2 = some (ep, r3) ∧ r3.length ≤ r2.length ∧ Reach (.after v) r3 := by
  cases r2 with
  | nil => exact absurd h not_reach_num_nil
  | cons x y =>
    by_cases hm : isExpMark x = true
    · rw [reach_cons, hmark x y rfl hm] at h
      have hm' : (x == 0x65 || x == 0x45) = true := hm
      cases y with
      | nil => exact absurd h not_reach_num_nil
      | cons s y =>
        rw [reach_cons] at h
        by_cases hs : (s == 0x2B || s == 0x2D) = true
        · simp only [stepS, numStep, hs, ↓reduceIte] at h
          cases y with
          | nil => exact absurd h not_reach_num_nil
          | cons d z =>
            rw [reach_cons] at h
            by_cases hd : isDigit d = true
            · simp only [stepS, numStep, hd, ↓reduceIte] at h
              have he := exp_sound h
              refine ⟨x :: [s] ++ d :: (digits z).1, _, ?_, ?_, he⟩
              · rcases Bool.or_eq_true _ _ |>.mp hs with hs | hs <;>
                  (have := beq_iff_eq.mp hs; subst this; simp [expoS, hm', digits_cons_digit hd])
              · have := digits_snd_length z; simp only [List.length_cons]; omega
            · simp [stepS, numStep, hd] at h; exact absurd h (not_reach_dead _)
        · have hs1 : s ≠ 0x2B := by intro e; subst e; simp at hs
          have hs2 : s ≠ 0x2D := by intro e; subst e; simp at hs
          simp only [stepS, numStep, Bool.not_eq_true] at h
          rw [show (s == 0x2B || s == 0x2D) = false by simpa using hs] at h
          by_cases hd : isDigit s = true
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
            have he := exp_sound h
            refine ⟨x :: s :: (digits y).1, _, ?_, ?_, he⟩
            · simp [expoS, hm', hs1, hs2, digits_cons_digit hd]
            · have := digits_snd_length y; simp only [List.length_cons]; omega
          · simp [hd] at h; exact absurd h (not_reach_dead _)
    · have hm' : (x == 0x65 || x == 0x45) = false := by simpa [isExpMark] using hm
      refine ⟨[], x :: y, by simp [expoS, hm'], Nat.le_refl _, ?_⟩
      exact reach_after_of_step (hexit x y rfl (by simpa using hm)) h

theorem frac_sound {v : VC} {n : Nm} {r1 : List UInt8} (hn : n = .zero ∨ n = .int)
    (h : Reach (.num v n) r1) (hint : n = .int → ∀ x y, r1 = x :: y → isDigit x = false) :
    ∃ fp r2 ep r3, fracS r1 = some (fp, r2) ∧ expoS r2 = some (ep, r3) ∧ r3.length ≤ r1.length ∧
      Reach (.after v) r3 := by
  cases r1 with
  | nil => exact absurd h not_reach_num_nil
  | cons x y =>
    by_cases hx : x = 0x2E
    · subst hx
      rw [reach_cons] at h
      have : stepS true (.num v n) 0x2E = .num v .dot := by
        rcases hn with rfl | rfl <;> simp [stepS, numStep, isDigit]
      rw [this] at h
      cases y with
      | nil => exact absurd h not_reach_num_nil
      | cons d z =>
        rw [reach_cons] at h
        by_cases hd : isDigit d = true
        · simp only [stepS, numStep, hd, ↓reduceIte] at h
          rw [Reach, runS_digits v .frac (by simp)] at h
          obtain ⟨ep, r3, he, hl, hr⟩ := expo_sound h
            (fun x' y' hxy hm => by
              have := digits_snd_head hxy
              simp [stepS, numStep, this, Bool.not_eq_true] at hm ⊢; simp [hm])
            (fun x' y' hxy hm => by
              have := digits_snd_head hxy
              simp [stepS, numStep, this, hm])
          refine ⟨0x2E :: d :: (digits z).1, _, ep, r3, ?_, he, ?_, hr⟩
          · simp [fracS, digits_cons_digit hd]
          · have := digits_snd_length z; simp only [List.length_cons]; omega
        · simp [stepS, numStep, hd] at h; exact absurd h (not_reach_dead _)
    · obtain ⟨ep, r3, he, hl, hr⟩ := expo_sound h
        (fun x' y' hxy hm => by
          cases hxy
          rcases hn with rfl | rfl
          · simp [stepS, numStep, hx, Bool.not_eq_true] at hm ⊢; simp [hm]
          · have := hint rfl _ _ rfl
            simp [stepS, numStep, hx, this, Bool.not_eq_true] at hm ⊢; simp [hm])
        (fun x' y' hxy hm => by
          cases hxy
          rcases hn with rfl | rfl
          · simp [stepS, numStep, hx, hm]
          · have := hint rfl _ _ rfl
            simp [stepS, numStep, hx, this, hm])
      exact ⟨[], x :: y, ep, r3, by simp [fracS, hx], he, hl, hr⟩

theorem number_sound {v : VC} {b : UInt8} {t : List UInt8} (hb : b = 0x2D ∨ isDigit b = true)
    (h : Reach (valStart v b) t) :
    ∃ text r, number (b :: t) = some (text, r) ∧ r.length ≤ t.length ∧ Reach (.after v) r := by
  suffices hs : ∃ r, (numberS (b :: t)).map Prod.snd = some r ∧ r.length ≤ t.length ∧
      Reach (.after v) r by
    obtain ⟨r, hm, hl, hr⟩ := hs
    obtain ⟨⟨text, r'⟩, he, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨text, _, by rw [number_eq]; exact he, hl, hr⟩
  -- the integer part, and the state and bytes after it
  have hint : ∃ (sign r0 : List UInt8) (n : Nm) (r1 ip : List UInt8),
      signS (b :: t) = (sign, r0) ∧
      intS r0 = some (ip, r1) ∧ (n = .zero ∨ n = .int) ∧ Reach (.num v n) r1 ∧
      (n = .int → ∀ x y, r1 = x :: y → isDigit x = false) ∧ r1.length ≤ t.length := by
    rcases hb with rfl | hd
    · simp only [valStart] at h
      simp at h
      cases t with
      | nil => exact absurd h not_reach_num_nil
      | cons x t1 =>
        rw [reach_cons] at h
        by_cases h0 : x = 0x30
        · subst h0
          simp [stepS, numStep] at h
          exact ⟨_, _, .zero, t1, [0x30], rfl, by simp [intS], .inl rfl, h, by simp, by simp⟩
        · by_cases hd : isDigit x = true
          · simp [stepS, numStep, h0, hd] at h
            rw [Reach, runS_digits v .int (by simp)] at h
            refine ⟨_, _, .int, (digits t1).2, x :: (digits t1).1, rfl, ?_, .inr rfl, h,
              fun _ _ _ hxy => digits_snd_head hxy, ?_⟩
            · have : 0x31 ≤ x.toNat ∧ x.toNat ≤ 0x39 := by
                simp only [isDigit] at hd; u8norm at hd h0 ⊢; omega
              have h' : (decide (0x31 ≤ x) && decide (x ≤ 0x39)) = true := by u8norm; omega
              simp [intS, h0, h']
            · have := digits_snd_length t1; simp only [List.length_cons]; omega
          · simp [stepS, numStep, h0, hd] at h; exact absurd h (not_reach_dead _)
    · have hne : b ≠ 0x2D := by intro e; subst e; simp [isDigit] at hd
      have hsign : signS (b :: t) = ([], b :: t) := by simp [signS, hne]
      by_cases h0 : b = 0x30
      · subst h0
        simp [valStart] at h
        exact ⟨_, _, .zero, t, [0x30], hsign, by simp [intS], .inl rfl, h, by simp, Nat.le_refl _⟩
      · have hv : valStart v b = .num v .int := by
          have hr : 0x31 ≤ b.toNat ∧ b.toNat ≤ 0x39 := by
            simp only [isDigit] at hd; u8norm at hd h0 ⊢; omega
          unfold valStart
          simp only [hd]
          u8norm
          simp (disch := omega) only [ite_eq_right, ite_true]
        rw [hv, Reach, runS_digits v .int (by simp)] at h
        refine ⟨_, _, .int, (digits t).2, b :: (digits t).1, hsign, ?_, .inr rfl, h,
          fun _ _ _ hxy => digits_snd_head hxy, digits_snd_length t⟩
        have : (decide (0x31 ≤ b) && decide (b ≤ 0x39)) = true := by
          simp only [isDigit] at hd; u8norm at hd h0 ⊢; omega
        simp [intS, h0, this]
  obtain ⟨sign, r0, n, r1, ip, hsg, hi, hn, hr1, hd1, hl1⟩ := hint
  obtain ⟨fp, r2, ep, r3, hf, he, hl, hr⟩ := frac_sound hn hr1 hd1
  refine ⟨r3, ?_, by omega, hr⟩
  simp only [numberS, hsg, hi, hf, he]
  rfl

theorem not_reach_lit_nil {v : VC} {l : Lt} : ¬ Reach (.lit v l) [] := by simp [Reach, runS]

theorem lit_step {v : VC} {l l' : Lt} {x c : UInt8} {y : List UInt8}
    (hs : litStep v l = fun b => if b == c then .lit v l' else .dead)
    (h : Reach (.lit v l) (x :: y)) : x = c ∧ Reach (.lit v l') y := by
  rw [reach_cons] at h
  simp only [stepS, hs] at h
  by_cases hx : x = c
  · subst hx; simp at h; exact ⟨rfl, h⟩
  · simp [hx] at h; exact absurd h (not_reach_dead _)

theorem lit_last {v : VC} {l : Lt} {x c : UInt8} {y : List UInt8}
    (hs : litStep v l = fun b => if b == c then .after v else .dead)
    (h : Reach (.lit v l) (x :: y)) : x = c ∧ Reach (.after v) y := by
  rw [reach_cons] at h
  simp only [stepS, hs] at h
  by_cases hx : x = c
  · subst hx; simp at h; exact ⟨rfl, h⟩
  · simp [hx] at h; exact absurd h (not_reach_dead _)

theorem lit_t_sound {v : VC} {t : List UInt8} (h : Reach (.lit v .t1) t) :
    ∃ r, t = 0x72 :: 0x75 :: 0x65 :: r ∧ Reach (.after v) r := by
  match t, h with
  | [], h => exact absurd h not_reach_lit_nil
  | [_], h => exact absurd (lit_step rfl h).2 not_reach_lit_nil
  | [_, _], h => exact absurd (lit_step rfl (lit_step rfl h).2).2 not_reach_lit_nil
  | x :: y :: z :: r, h =>
    obtain ⟨_, h⟩ := lit_step rfl h
    obtain ⟨_, h⟩ := lit_step rfl h
    obtain ⟨_, h⟩ := lit_last rfl h
    exact ⟨r, by simp_all, h⟩

theorem lit_f_sound {v : VC} {t : List UInt8} (h : Reach (.lit v .f1) t) :
    ∃ r, t = 0x61 :: 0x6C :: 0x73 :: 0x65 :: r ∧ Reach (.after v) r := by
  match t, h with
  | [], h => exact absurd h not_reach_lit_nil
  | [_], h => exact absurd (lit_step rfl h).2 not_reach_lit_nil
  | [_, _], h => exact absurd (lit_step rfl (lit_step rfl h).2).2 not_reach_lit_nil
  | [_, _, _], h =>
    exact absurd (lit_step rfl (lit_step rfl (lit_step rfl h).2).2).2 not_reach_lit_nil
  | x :: y :: z :: w :: r, h =>
    obtain ⟨_, h⟩ := lit_step rfl h
    obtain ⟨_, h⟩ := lit_step rfl h
    obtain ⟨_, h⟩ := lit_step rfl h
    obtain ⟨_, h⟩ := lit_last rfl h
    exact ⟨r, by simp_all, h⟩

theorem lit_n_sound {v : VC} {t : List UInt8} (h : Reach (.lit v .n1) t) :
    ∃ r, t = 0x75 :: 0x6C :: 0x6C :: r ∧ Reach (.after v) r := by
  match t, h with
  | [], h => exact absurd h not_reach_lit_nil
  | [_], h => exact absurd (lit_step rfl h).2 not_reach_lit_nil
  | [_, _], h => exact absurd (lit_step rfl (lit_step rfl h).2).2 not_reach_lit_nil
  | x :: y :: z :: r, h =>
    obtain ⟨_, h⟩ := lit_step rfl h
    obtain ⟨_, h⟩ := lit_step rfl h
    obtain ⟨_, h⟩ := lit_last rfl h
    exact ⟨r, by simp_all, h⟩


/-! ## Values, objects, arrays -/

/-- What `members` does after a member's value: `,` and the next member, or `}`. -/
def membersAfter (f : Nat) (r3 : List UInt8) : Option (List (List Nat × Value) × List UInt8) :=
  match skipWs r3 with
  | 0x2C :: r4 => members f (skipWs r4)
  | 0x7D :: r4 => some ([], r4)
  | _ => none

theorem members_step {f : Nat} {r r1 r2 r3 : List UInt8} {k : List Nat} {v : Value}
    (h1 : strBody (f + 1) r = some (k, r1)) (h2 : skipWs r1 = 0x3A :: r2)
    (h3 : value f (skipWs r2) = some (v, r3)) :
    members (f + 1) (0x22 :: r) = (membersAfter f r3).map (fun p => ((k, v) :: p.1, p.2)) := by
  simp only [members, h1, h2, h3, membersAfter]
  split <;> simp_all

/-- What `elements` does after an element: `,` and the next element, or `]`. -/
def elementsAfter (f : Nat) (r : List UInt8) : Option (List Value × List UInt8) :=
  match skipWs r with
  | 0x2C :: r' => elements f (skipWs r')
  | 0x5D :: r' => some ([], r')
  | _ => none

theorem elements_step {f : Nat} {bs r : List UInt8} {v : Value}
    (h : value f bs = some (v, r)) :
    elements (f + 1) bs = (elementsAfter f r).map (fun p => (v :: p.1, p.2)) := by
  simp only [elements, h, elementsAfter]
  split <;> simp_all

theorem value_obj (f : Nat) (r : List UInt8) :
    value (f + 1) (0x7B :: r) = match skipWs r with
      | 0x7D :: r' => some (.obj [], r')
      | r' => (members f r').map fun (ms, r'') => (.obj ms, r'') := rfl

theorem value_arr (f : Nat) (r : List UInt8) :
    value (f + 1) (0x5B :: r) = match skipWs r with
      | 0x5D :: r' => some (.arr [], r')
      | r' => (elements f r').map fun (xs, r'') => (.arr xs, r'') := rfl

theorem value_str (f : Nat) (r : List UInt8) :
    value (f + 1) (0x22 :: r) = (strBody (f + 1) r).map fun (us, r') => (.str us, r') := rfl

theorem value_num {f : Nat} {b : UInt8} {r : List UInt8} (hb : b = 0x2D ∨ isDigit b = true) :
    value (f + 1) (b :: r) = (number (b :: r)).map fun (t, r) => (.num t, r) := by
  rcases hb with rfl | hb
  · simp [value]
  · unfold value
    split <;> simp_all [isDigit]

theorem not_reach_ws_nil {s : St} (hs : s ≠ .done) : ¬ Reach s [] := fun h => hs h

/-- The head of `skipWs bs` for a state that loops on whitespace and is not `done`. -/
theorem reach_skipWs {s : St} (hs : ∀ b, isWs b = true → stepS true s b = s) (hd : s ≠ .done)
    {bs : List UInt8} (h : Reach s bs) :
    ∃ b t, skipWs bs = b :: t ∧ isWs b = false ∧ Reach (stepS true s b) t := by
  rw [Reach, runS_skipWs true s hs] at h
  cases hsk : skipWs bs with
  | nil => rw [hsk] at h; exact absurd h hd
  | cons b t => rw [hsk] at h; exact ⟨b, t, rfl, skipWs_head hsk, h⟩

/-- **A scalar value** (string, number, literal) is read as `value` reads it. -/
theorem scalar_sound {v : VC} {b : UInt8} {t : List UInt8} (h : Reach (valStart v b) t)
    (hobj : valStart v b ≠ .objOpen) (harr : valStart v b ≠ .arrOpen) :
    ∃ val r, (∀ f, (b :: t).length ≤ f + r.length → value f (b :: t) = some (val, r)) ∧
      r.length < t.length + 1 ∧
      Reach (.after v) r := by
  by_cases hq : b = 0x22
  · subst hq
    simp [valStart] at h
    obtain ⟨us, r, hb, hl, hr⟩ := str_sound (.val v) t h
    refine ⟨.str us, r, fun f hf => ?_, by omega, hr⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf hl ⊢; omega⟩
    rw [value_str, hb (f + 1) (by simp at hf; omega)]; rfl
  by_cases ho : b = 0x7B
  · subst ho
    cases v <;> simp [valStart] at h hobj
    all_goals exact absurd h (not_reach_dead _)
  by_cases ha : b = 0x5B
  · subst ha
    cases v <;> simp [valStart] at h harr
    all_goals exact absurd h (not_reach_dead _)
  by_cases ht : b = 0x74
  · subst ht
    simp [valStart] at h
    obtain ⟨r, rfl, hr⟩ := lit_t_sound h
    refine ⟨.bool true, r, fun f hf => ?_, by simp; omega, hr⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf ⊢; omega⟩
    simp [value]
  by_cases hf : b = 0x66
  · subst hf
    simp [valStart] at h
    obtain ⟨r, rfl, hr⟩ := lit_f_sound h
    refine ⟨.bool false, r, fun f hf => ?_, by simp; omega, hr⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf ⊢; omega⟩
    simp [value]
  by_cases hn : b = 0x6E
  · subst hn
    simp [valStart] at h
    obtain ⟨r, rfl, hr⟩ := lit_n_sound h
    refine ⟨.null, r, fun f hf => ?_, by simp; omega, hr⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf ⊢; omega⟩
    simp [value]
  by_cases hnum : b = 0x2D ∨ isDigit b = true
  · obtain ⟨text, r, he, hl, hr⟩ := number_sound hnum h
    refine ⟨.num text, r, fun f hf => ?_, by omega, hr⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf hl ⊢; omega⟩
    rw [value_num hnum, he]; rfl
  · exfalso
    have hm : b ≠ 0x2D := fun e => hnum (.inl e)
    have hd : isDigit b = false := by simpa using fun e => hnum (.inr e)
    have h0 : b ≠ 0x30 := by intro e; subst e; simp [isDigit] at hd
    have : valStart v b = .dead := by simp [valStart, hq, ho, ha, ht, hf, hn, hm, h0, hd]
    rw [this] at h
    exact not_reach_dead _ h

theorem valExp_ws (v : VC) : ∀ b, isWs b = true → stepS true (.valExp v) b = .valExp v := by
  intro b hb; simp [stepS, hb]

/-- **A value inside a nested object or array**: a scalar. -/
theorem nval_sound {v : VC} (hv : v ≠ .tl) {bs : List UInt8} (h : Reach (.valExp v) bs) :
    ∃ val r, (∀ f, (skipWs bs).length ≤ f + r.length → value f (skipWs bs) = some (val, r)) ∧
      r.length < (skipWs bs).length ∧ Reach (.after v) r := by
  obtain ⟨b, t, hsk, hws, hr⟩ := reach_skipWs (valExp_ws v) (by simp) h
  simp only [stepS, hws, Bool.false_eq_true, ↓reduceIte] at hr
  have hno : ∀ s, s = .objOpen ∨ s = .arrOpen → valStart v b ≠ s := by
    intro s hs he
    unfold valStart at he
    repeat' split at he
    all_goals first | (rcases hs with rfl | rfl <;> cases he) | simp_all
  obtain ⟨val, r, hb, hl, hra⟩ := scalar_sound hr (hno _ (.inl rfl)) (hno _ (.inr rfl))
  rw [hsk]
  exact ⟨val, r, fun f hf => hb f hf, by simpa using hl, hra⟩

theorem objKeyExp_ws : ∀ b, isWs b = true → stepS true .objKeyExp b = .objKeyExp := by
  intro b hb; simp [stepS, hb]
theorem objColon_ws : ∀ b, isWs b = true → stepS true .objColon b = .objColon := by
  intro b hb; simp [stepS, hb]
theorem objOpen_ws : ∀ b, isWs b = true → stepS true .objOpen b = .objOpen := by
  intro b hb; simp [stepS, hb]
theorem arrOpen_ws : ∀ b, isWs b = true → stepS true .arrOpen b = .arrOpen := by
  intro b hb; simp [stepS, hb]
theorem after_ws (v : VC) : ∀ b, isWs b = true → stepS true (.after v) b = .after v := by
  intro b hb; simp [stepS, afterStep, hb]
theorem keyExp_ws : ∀ b, isWs b = true → stepS true .keyExp b = .keyExp := by
  intro b hb; simp [stepS, hb]
theorem colon_ws : ∀ b, isWs b = true → stepS true .colon b = .colon := by
  intro b hb; simp [stepS, hb]

theorem skipWs_cons_length {bs t : List UInt8} {b : UInt8} (h : skipWs bs = b :: t) :
    t.length < bs.length := by
  have := skipWs_length_le bs; rw [h] at this; simp at this; omega

/-- **The members of an object nested in a top-level member**, from the first key on. -/
theorem objmem_sound : ∀ (bs : List UInt8), Reach .objKeyExp bs →
    ∃ ms r, (∀ f, (skipWs bs).length ≤ f + r.length → members f (skipWs bs) = some (ms, r)) ∧
      r.length < (skipWs bs).length ∧ Reach (.after .tl) r
  | bs, h => by
    obtain ⟨b, t, hsk, hws, hr⟩ := reach_skipWs objKeyExp_ws (by simp) h
    by_cases hq : b = 0x22
    · subst hq
      simp only [stepS, hws, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hr
      obtain ⟨k, r1, hk, hl1, hr1⟩ := str_sound .nKey t hr
      obtain ⟨b2, r2, hsk2, hws2, hr2⟩ := reach_skipWs objColon_ws (by simp) hr1
      by_cases hc : b2 = 0x3A
      · subst hc
        simp only [stepS, hws2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hr2
        obtain ⟨val, r3, hv, hl3, hr3⟩ := nval_sound (by simp) hr2
        obtain ⟨b3, r4, hsk3, hws3, hr4⟩ := reach_skipWs (after_ws .obj) (by simp) hr3
        have hl2 := skipWs_cons_length hsk2
        have hl4 := skipWs_cons_length hsk3
        have hl2' := skipWs_length_le r2
        simp only [stepS, afterStep, hws3, Bool.false_eq_true, ↓reduceIte] at hr4
        by_cases hcomma : b3 = 0x2C
        · subst hcomma
          simp only [beq_self_eq_true, ↓reduceIte] at hr4
          obtain ⟨ms, r, hm, hlm, hrm⟩ := objmem_sound r4 hr4
          have hl5 := skipWs_length_le r4
          refine ⟨(k, val) :: ms, r, fun f hf => ?_, by rw [hsk]; simp; omega, hrm⟩
          rw [hsk] at hf ⊢
          obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
          rw [members_step (hk (f + 1) (by simp at hf; omega)) hsk2
            (hv f (by simp at hf; omega))]
          simp only [membersAfter, hsk3]
          rw [hm f (by simp at hf; omega)]; rfl
        · by_cases hclose : b3 = 0x7D
          · subst hclose
            simp only [show ((0x7D : UInt8) == 0x2C) = false from rfl, beq_self_eq_true,
              Bool.false_eq_true, ↓reduceIte] at hr4
            refine ⟨[(k, val)], r4, fun f hf => ?_, by rw [hsk]; simp; omega, hr4⟩
            rw [hsk] at hf ⊢
            obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
            rw [members_step (hk (f + 1) (by simp at hf; omega)) hsk2
              (hv f (by simp at hf; omega))]
            simp [membersAfter, hsk3]
          · simp [hcomma, hclose] at hr4; exact absurd hr4 (not_reach_dead _)
      · simp [stepS, hws2, hc] at hr2; exact absurd hr2 (not_reach_dead _)
    · simp [stepS, hws, hq] at hr; exact absurd hr (not_reach_dead _)
termination_by bs => bs.length
decreasing_by
  have := skipWs_cons_length hsk; have := skipWs_cons_length hsk2
  have := skipWs_cons_length hsk3; have := skipWs_length_le r2; omega

/-- **An object as a top-level member's value**, after its `{`. -/
theorem objOpen_sound {t : List UInt8} (h : Reach .objOpen t) :
    ∃ val r, (∀ f, (0x7B :: t).length ≤ f + r.length → value f (0x7B :: t) = some (val, r)) ∧
      r.length < t.length + 1 ∧ Reach (.after .tl) r := by
  obtain ⟨b, t', hsk, hws, hr⟩ := reach_skipWs objOpen_ws (by simp) h
  have hl := skipWs_cons_length hsk
  by_cases hc : b = 0x7D
  · subst hc
    simp only [stepS, hws, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hr
    refine ⟨.obj [], t', fun f hf => ?_, by omega, hr⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    rw [value_obj, hsk]; simp
  by_cases hq : b = 0x22
  · subst hq
    have hk : Reach .objKeyExp (0x22 :: t') := by
      rw [reach_cons]; simpa [stepS, hws] using hr
    obtain ⟨ms, r, hm, hlm, hrm⟩ := objmem_sound _ hk
    rw [skipWs_of_not_ws (by decide)] at hm hlm
    refine ⟨.obj ms, r, fun f hf => ?_, by simp at hlm; omega, hrm⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf hlm; omega⟩
    rw [value_obj, hsk]
    have : (match (0x22 : UInt8) :: t' with
        | 0x7D :: r' => some (Value.obj [], r')
        | r' => (members f r').map fun (ms, r'') => (Value.obj ms, r'')) =
        (members f (0x22 :: t')).map fun (ms, r'') => (Value.obj ms, r'') := by
      split
      · next he => cases (List.cons.inj he).1
      · rfl
    rw [this, hm f (by simp at hf ⊢; omega)]; rfl
  · simp [stepS, hws, hc, hq] at hr; exact absurd hr (not_reach_dead _)

/-- **The elements of an array nested in a top-level member**, from the first element on. -/
theorem elems_sound : ∀ (bs : List UInt8), Reach (.valExp .arr) bs →
    ∃ xs r, (∀ f, (skipWs bs).length ≤ f + r.length → elements f (skipWs bs) = some (xs, r)) ∧
      r.length < (skipWs bs).length ∧ Reach (.after .tl) r
  | bs, h => by
    obtain ⟨val, r3, hv, hl3, hr3⟩ := nval_sound (by simp) h
    obtain ⟨b3, r4, hsk3, hws3, hr4⟩ := reach_skipWs (after_ws .arr) (by simp) hr3
    have hl4 := skipWs_cons_length hsk3
    simp only [stepS, afterStep, hws3, Bool.false_eq_true, ↓reduceIte] at hr4
    by_cases hcomma : b3 = 0x2C
    · subst hcomma
      simp only [beq_self_eq_true, ↓reduceIte] at hr4
      obtain ⟨xs, r, hm, hlm, hrm⟩ := elems_sound r4 hr4
      have hl5 := skipWs_length_le r4
      refine ⟨val :: xs, r, fun f hf => ?_, by omega, hrm⟩
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [elements_step (hv f (by omega))]
      simp only [elementsAfter, hsk3]
      rw [hm f (by omega)]; rfl
    · by_cases hclose : b3 = 0x5D
      · subst hclose
        simp only [show ((0x5D : UInt8) == 0x2C) = false from rfl, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte] at hr4
        refine ⟨[val], r4, fun f hf => ?_, by omega, hr4⟩
        obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        rw [elements_step (hv f (by omega))]
        simp [elementsAfter, hsk3]
      · simp [hcomma, hclose] at hr4; exact absurd hr4 (not_reach_dead _)
termination_by bs => bs.length
decreasing_by
  have := skipWs_cons_length hsk3; have := skipWs_length_le bs; omega

/-- **An array as a top-level member's value**, after its `[`. -/
theorem arrOpen_sound {t : List UInt8} (h : Reach .arrOpen t) :
    ∃ val r, (∀ f, (0x5B :: t).length ≤ f + r.length → value f (0x5B :: t) = some (val, r)) ∧
      r.length < t.length + 1 ∧ Reach (.after .tl) r := by
  obtain ⟨b, t', hsk, hws, hr⟩ := reach_skipWs arrOpen_ws (by simp) h
  have hl := skipWs_cons_length hsk
  by_cases hc : b = 0x5D
  · subst hc
    simp only [stepS, hws, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hr
    refine ⟨.arr [], t', fun f hf => ?_, by omega, hr⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    rw [value_arr, hsk]; simp
  · have hk : Reach (.valExp .arr) (b :: t') := by
      rw [reach_cons]; simpa [stepS, hws, hc] using hr
    obtain ⟨xs, r, hm, hlm, hrm⟩ := elems_sound _ hk
    rw [skipWs_of_not_ws hws] at hm hlm
    refine ⟨.arr xs, r, fun f hf => ?_, by simp at hlm; omega, hrm⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf hlm; omega⟩
    rw [value_arr, hsk]
    have : (match b :: t' with
        | 0x5D :: r' => some (Value.arr [], r')
        | r' => (elements f r').map fun (xs, r'') => (Value.arr xs, r'')) =
        (elements f (b :: t')).map fun (xs, r'') => (Value.arr xs, r'') := by
      split
      · next he => exact absurd (List.cons.inj he).1 hc
      · rfl
    rw [this, hm f (by simp at hf ⊢; omega)]; rfl


macro "u8num" : tactic => `(tactic| (
  simp only [utf8Char, isTail, List.cons_append, List.nil_append]
  u8norm
  simp only [UInt8.toNat_ofNat']
  simp (disch := omega) only [ite_true, ite_false, ite_eq_left, ite_eq_right]
  try u8norm
  try simp only [UInt8.toNat_ofNat']
  try simp (disch := omega) only [ite_true, ite_false, ite_eq_left, ite_eq_right]
  try simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  try omega))

theorem utf8Char_encode2 (c : Nat) (h1 : 0x80 ≤ c) (h2 : c < 0x800) (Z : List UInt8) :
    utf8Char (PanZk.Passkey.utf8Encode c ++ Z) = some (c, Z) := by
  rw [PanZk.Passkey.utf8Encode, ite_eq_right (by omega), ite_eq_left h2]
  u8num

theorem utf8Char_encode3 (c : Nat) (h1 : 0x800 ≤ c) (h2 : c < 0x10000)
    (hs : ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF)) (Z : List UInt8) :
    utf8Char (PanZk.Passkey.utf8Encode c ++ Z) = some (c, Z) := by
  rw [PanZk.Passkey.utf8Encode, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
  by_cases ha : c < 0x1000
  · u8num
  by_cases hb : 0xD000 ≤ c ∧ c < 0xE000
  · u8num
  · u8num

theorem utf8Char_encode_surr (c : Nat) (hs : 0xD800 ≤ c ∧ c ≤ 0xDFFF) (Z : List UInt8) :
    utf8Char (PanZk.Passkey.utf8Encode c ++ Z) = none := by
  rw [PanZk.Passkey.utf8Encode, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  u8num

theorem utf8Char_encode4 (c : Nat) (h1 : 0x10000 ≤ c) (h2 : c ≤ 0x10FFFF) (Z : List UInt8) :
    utf8Char (PanZk.Passkey.utf8Encode c ++ Z) = some (c, Z) := by
  rw [PanZk.Passkey.utf8Encode, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases ha : c < 0x40000
  · u8num
  by_cases hb : c < 0x100000
  · u8num
  · u8num

theorem hexVal_hexLower {k : Nat} (hk : k < 16) : hexVal (PanZk.Passkey.hexLower k) = some k := by
  unfold PanZk.Passkey.hexLower hexVal
  by_cases h : k < 10
  · simp only [h, ↓reduceIte]; u8norm; simp only [UInt8.toNat_ofNat']
    simp (disch := omega) only [ite_true, ite_eq_left]; congr 1; omega
  · simp only [h, ↓reduceIte]; u8norm; simp only [UInt8.toNat_ofNat']
    simp (disch := omega) only [ite_true, ite_false, ite_eq_left, ite_eq_right]; congr 1; omega

theorem strBody_nonspecial {f : Nat} {b : UInt8} {rest : List UInt8} (hb : 0x80 ≤ b.toNat) :
    strBody (f + 1) (b :: rest) = match utf8Char (b :: rest) with
      | none => none
      | some (c, r') => (strBody f r').map fun (us, r'') => (utf16 c ++ us, r'') := by
  have h1 : b ≠ 0x22 := by intro e; subst e; simp at hb
  have h2 : b ≠ 0x5C := by intro e; subst e; simp at hb
  have h3 : ¬ b < 0x20 := by u8norm; omega
  simp [strBody, h1, h2, h3]
  rfl

theorem utf8Encode_head {c : Nat} (hc : 0x80 ≤ c) (hc' : c ≤ 0x10FFFF) (Z : List UInt8) :
    ∃ b rest, PanZk.Passkey.utf8Encode c ++ Z = b :: rest ∧ 0x80 ≤ b.toNat := by
  unfold PanZk.Passkey.utf8Encode
  rw [ite_eq_right (by omega)]
  split
  · exact ⟨_, _, rfl, by simp only [UInt8.toNat_ofNat']; omega⟩
  split
  · exact ⟨_, _, rfl, by simp only [UInt8.toNat_ofNat']; omega⟩
  · exact ⟨_, _, rfl, by simp only [UInt8.toNat_ofNat']; omega⟩

/-- One code point of `CCDToString` is read back by `strBody` as its UTF-16 units, or not at all
(an encoded surrogate, which is not UTF-8). -/
theorem ccd_step (c : Nat) (hc : c ≤ 0x10FFFF) (f : Nat) (Z : List UInt8) :
    strBody (f + 1) (PanZk.Passkey.ccdChar c ++ Z) = none ∨
    strBody (f + 1) (PanZk.Passkey.ccdChar c ++ Z) =
      (strBody f Z).map (fun p => (utf16 c ++ p.1, p.2)) := by
  unfold PanZk.Passkey.ccdChar
  by_cases hq : c = 0x22
  · subst hq; right; simp [strBody, shortEscape, utf16]
  by_cases hs : c = 0x5C
  · subst hs; right; simp [strBody, shortEscape, utf16]
  simp only [hq, hs, ↓reduceIte]
  split
  · next hraw =>
    by_cases ha : c < 0x80
    · right
      have hb : (UInt8.ofNat c).toNat = c := by simp only [UInt8.toNat_ofNat']; omega
      have e : PanZk.Passkey.utf8Encode c = [UInt8.ofNat c] := by
        simp [PanZk.Passkey.utf8Encode, ha]
      rw [e]
      have h1 : UInt8.ofNat c ≠ 0x22 := by intro e; rw [← UInt8.toNat_inj, hb] at e; simp at e; omega
      have h2 : UInt8.ofNat c ≠ 0x5C := by intro e; rw [← UInt8.toNat_inj, hb] at e; simp at e; omega
      have h3 : ¬ UInt8.ofNat c < 0x20 := by u8norm; rw [hb]; omega
      have hu := utf8Char_ascii (t := Z) (show (UInt8.ofNat c).toNat < 128 by omega)
      rw [hb] at hu
      simp only [List.singleton_append]
      simp [strBody, h1, h2, h3, hu]
    · obtain ⟨b, rest, he, hb⟩ := utf8Encode_head (c := c) (by omega) hc Z
      rw [he, strBody_nonspecial hb, ← he]
      by_cases h2 : c < 0x800
      · right; rw [utf8Char_encode2 c (by omega) h2]
      by_cases h3 : c < 0x10000
      · by_cases hsur : 0xD800 ≤ c ∧ c ≤ 0xDFFF
        · left; rw [utf8Char_encode_surr c hsur]
        · right; rw [utf8Char_encode3 c (by omega) h3 hsur]
      · right; rw [utf8Char_encode4 c (by omega) hc]
  · next hnraw =>
    right
    have hlt : c < 0x20 := by omega
    have e0 := hexVal_hexLower (k := c / 4096 % 16) (by omega)
    have e1 := hexVal_hexLower (k := c / 256 % 16) (by omega)
    have e2 := hexVal_hexLower (k := c / 16 % 16) (by omega)
    have e3 := hexVal_hexLower (k := c % 16) (by omega)
    simp only [List.cons_append, List.nil_append]
    simp [strBody, shortEscape, e0, e1, e2, e3, utf16, show c < 65536 by omega]
    have : ((c / 4096 % 16 * 16 + c / 256 % 16) * 16 + c / 16 % 16) * 16 + c % 16 = c := by omega
    rw [this]

/-- `CCDToString`'s body is read back as the UTF-16 units of its code points, when it is read at
all. -/
theorem ccd_roundtrip (s : List Nat) (hs : ∀ c ∈ s, c ≤ 0x10FFFF) (X : List UInt8) :
    ∀ (f : Nat) (us : List Nat) (r : List UInt8),
      strBody f (s.flatMap PanZk.Passkey.ccdChar ++ 0x22 :: X) = some (us, r) →
      us = s.flatMap utf16 ∧ r = X := by
  induction s with
  | nil =>
    intro f us r h
    cases f with
    | zero => simp [strBody] at h
    | succ f => simp [strBody] at h; exact ⟨by rw [h.1]; rfl, h.2.symm⟩
  | cons c s ih =>
    intro f us r h
    cases f with
    | zero => simp [strBody] at h
    | succ f =>
      rw [List.flatMap_cons, List.append_assoc] at h
      rcases ccd_step c (hs c (by simp)) f _ with hn | he
      · rw [hn] at h; cases h
      · rw [he] at h
        obtain ⟨⟨us', r'⟩, hb, hp⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hp
        obtain ⟨h1, h2⟩ := ih (fun c hc => hs c (by simp [hc])) f us' r' hb
        subst h1 h2
        exact ⟨by rw [← hp.1, List.flatMap_cons], hp.2.symm⟩

/-- A string body of characters that need neither escape nor UTF-8 decoding. -/
def Plain (q : List UInt8) : Prop :=
  ∀ b ∈ q, 0x20 ≤ b.toNat ∧ b.toNat < 0x80 ∧ b ≠ 0x22 ∧ b ≠ 0x5C

theorem strBody_plain (q : List UInt8) (hq : Plain q) (X : List UInt8) :
    ∀ f, q.length < f → strBody f (q ++ 0x22 :: X) = some (q.map UInt8.toNat, X) := by
  induction q with
  | nil =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp [strBody]
  | cons b q ih =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    obtain ⟨h1, h2, h3, h4⟩ := hq b (by simp)
    have := strBody_cons_char (f := f) h3 h4 (by u8norm; omega) (utf8Char_ascii (t := q ++ 0x22 :: X) h2)
      (ih (fun x hx => hq x (by simp [hx])) f (by simp at hf; omega))
    rw [List.cons_append, this]
    simp [utf16, show b.toNat < 65536 by omega]

theorem isB64_b64urlChar (v : Nat) : isB64 (PanZk.Passkey.b64urlChar v) = true := by
  unfold PanZk.Passkey.b64urlChar isB64
  split
  · u8norm; simp only [UInt8.toNat_ofNat']; omega
  split
  · u8norm; simp only [UInt8.toNat_ofNat']; omega
  split
  · u8norm; simp only [UInt8.toNat_ofNat']; omega
  split <;> decide

theorem base64url_b64 : ∀ (ch : List UInt8), ∀ b ∈ PanZk.Passkey.base64url ch, isB64 b = true
  | a :: b :: c :: r => by
    intro x hx
    simp only [PanZk.Passkey.base64url, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with (h | h | h | h) | h
    any_goals (subst h; exact isB64_b64urlChar _)
    exact base64url_b64 r x h
  | [a, b] => by
    intro x hx
    simp only [PanZk.Passkey.base64url, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h <;> (subst h; exact isB64_b64urlChar _)
  | [a] => by
    intro x hx
    simp only [PanZk.Passkey.base64url, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h <;> (subst h; exact isB64_b64urlChar _)
  | [] => by simp [PanZk.Passkey.base64url]

theorem isB64_plain {b : UInt8} (h : isB64 b = true) :
    0x20 ≤ b.toNat ∧ b.toNat < 0x80 ∧ b ≠ 0x22 ∧ b ≠ 0x5C := by
  unfold isB64 at h; u8norm at h
  refine ⟨by omega, by omega, fun e => ?_, fun e => ?_⟩ <;> subst e <;> simp at h

theorem ccdChar_b64 {b : UInt8} (h : isB64 b = true) : PanZk.Passkey.ccdChar b.toNat = [b] := by
  obtain ⟨h1, h2, h3, h4⟩ := isB64_plain h
  have h3' : b.toNat ≠ 0x22 := fun e => h3 (UInt8.toNat_inj.mp e)
  have h4' : b.toNat ≠ 0x5C := fun e => h4 (UInt8.toNat_inj.mp e)
  unfold PanZk.Passkey.ccdChar PanZk.Passkey.utf8Encode
  rw [ite_eq_right h3', ite_eq_right h4', ite_eq_left (by omega), ite_eq_left h2, UInt8.ofNat_toNat]

theorem ccd_base64url (ch : List UInt8) :
    (PanZk.Passkey.codePoints (PanZk.Passkey.base64url ch)).flatMap PanZk.Passkey.ccdChar =
      PanZk.Passkey.base64url ch := by
  have := base64url_b64 ch
  generalize PanZk.Passkey.base64url ch = bs at this ⊢
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [PanZk.Passkey.codePoints, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ccdChar_b64 (this b (by simp)), ih (fun x hx => this x (by simp [hx]))]; rfl


/-! ## The members after the fourth -/

theorem valStart_tl_obj {b : UInt8} (h : valStart .tl b = .objOpen) : b = 0x7B := by
  unfold valStart at h
  by_cases hb : b = 0x7B
  · exact hb
  · have hq : b ≠ 0x22 := by intro e; subst e; simp at h
    simp [hq, hb] at h
    repeat' split at h
    all_goals cases h

theorem valStart_tl_arr {b : UInt8} (h : valStart .tl b = .arrOpen) : b = 0x5B := by
  unfold valStart at h
  by_cases hb : b = 0x5B
  · exact hb
  · have hq : b ≠ 0x22 := by intro e; subst e; simp at h
    have ho : b ≠ 0x7B := by intro e; subst e; simp at h
    simp [hq, hb, ho] at h
    repeat' split at h
    all_goals cases h

/-- **A top-level member's value.** -/
theorem tlval_sound {bs : List UInt8} (h : Reach (.valExp .tl) bs) :
    ∃ val r, (∀ f, (skipWs bs).length ≤ f + r.length → value f (skipWs bs) = some (val, r)) ∧
      r.length < (skipWs bs).length ∧ Reach (.after .tl) r := by
  obtain ⟨b, t, hsk, hws, hr⟩ := reach_skipWs (valExp_ws .tl) (by simp) h
  simp only [stepS, hws, Bool.false_eq_true, ↓reduceIte] at hr
  rw [hsk]
  by_cases ho : b = 0x7B
  · subst ho
    simp [valStart] at hr
    exact objOpen_sound hr
  by_cases ha : b = 0x5B
  · subst ha
    simp [valStart] at hr
    exact arrOpen_sound hr
  exact scalar_sound hr (fun e => ho (valStart_tl_obj e)) (fun e => ha (valStart_tl_arr e))

/-- The members after the fourth are keyed by no reserved name. -/
def TailOk (ms : List (List Nat × Value)) : Prop := ∀ m ∈ ms, KeyOk m.1

theorem trieNodes_zero : trieNodes.getD 0 [] = [] := by decide +kernel

/-- **What follows a top-level member's value**: `}`, or `,` and members keyed by no reserved
name, then `}`; and only whitespace after it. -/
theorem tail_sound : ∀ (bs : List UInt8), Reach (.after .tl) bs →
    ∃ ms r, (∀ f, bs.length ≤ f + r.length → membersAfter f bs = some (ms, r)) ∧
      r.length < bs.length ∧ TailOk ms ∧ Reach .done r
  | bs, h => by
    obtain ⟨b3, r4, hsk3, hws3, hr4⟩ := reach_skipWs (after_ws .tl) (by simp) h
    have hl4 := skipWs_cons_length hsk3
    simp only [stepS, afterStep, hws3, Bool.false_eq_true, ↓reduceIte] at hr4
    by_cases hclose : b3 = 0x7D
    · subst hclose
      simp only [show ((0x7D : UInt8) == 0x2C) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte] at hr4
      refine ⟨[], r4, fun f _ => by simp [membersAfter, hsk3], hl4, by simp [TailOk], hr4⟩
    by_cases hcomma : b3 = 0x2C
    · subst hcomma
      simp only [beq_self_eq_true, ↓reduceIte] at hr4
      obtain ⟨b, t, hsk, hws, hr⟩ := reach_skipWs keyExp_ws (by simp) hr4
      have hl := skipWs_cons_length hsk
      by_cases hq : b = 0x22
      · subst hq
        simp only [stepS, hws, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hr
        obtain ⟨k, r1, hk, hl1, hr1, hkey⟩ := trie_sound _ t hr
        rw [trieNodes_zero, List.map_nil, List.nil_append] at hkey
        obtain ⟨b2, r2, hsk2, hws2, hr2⟩ := reach_skipWs colon_ws (by simp) hr1
        have hl2 := skipWs_cons_length hsk2
        by_cases hc : b2 = 0x3A
        · subst hc
          simp only [stepS, hws2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hr2
          obtain ⟨val, r3, hv, hl3, hr3⟩ := tlval_sound hr2
          have hl2' := skipWs_length_le r2
          obtain ⟨ms, r, hm, hlm, hok, hrm⟩ := tail_sound r3 hr3
          refine ⟨(k, val) :: ms, r, fun f hf => ?_, by omega, ?_, hrm⟩
          · simp only [membersAfter, hsk3]
            rw [hsk]
            obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
            rw [members_step (hk (f + 1) (by omega)) hsk2 (hv f (by omega)), hm f (by omega)]
            rfl
          · intro m hm'
            simp only [List.mem_cons] at hm'
            rcases hm' with rfl | hm'
            · exact hkey
            · exact hok m hm'
        · simp [stepS, hws2, hc] at hr2; exact absurd hr2 (not_reach_dead _)
      · simp [stepS, hws, hq] at hr; exact absurd hr (not_reach_dead _)
    · simp [hcomma, hclose] at hr4; exact absurd hr4 (not_reach_dead _)
termination_by bs => bs.length
decreasing_by
  all_goals
    have := skipWs_cons_length hsk3; have := skipWs_cons_length hsk
    have := skipWs_cons_length hsk2; have := skipWs_length_le r2; omega


/-! ## The first four members -/

/-- The bytes of `limitedExpected` before the challenge string. -/
def preA : List UInt8 :=
  ascii "{\"type\":" ++ ccdToString (key "webauthn.get") ++ ascii ",\"challenge\":"
def preB : List UInt8 := ascii ",\"origin\":"
def preC : List UInt8 := ascii ",\"crossOrigin\":" ++ ascii "false"

theorem run_preA : runS true (.seg ⟨0, by decide⟩) (preA ++ [0x22]) = .chal := by decide +kernel
theorem run_preB : runS true (.seg ⟨36, by decide⟩) (preB ++ [0x22]) = .str .origin .normal := by
  decide +kernel
theorem run_preC : runS true (.seg ⟨47, by decide⟩) preC = .after .tl := by decide +kernel

theorem preA_eq : preA = [0x7B, 0x22] ++ ascii "type" ++ [0x22, 0x3A, 0x22] ++
    ascii "webauthn.get" ++ [0x22, 0x2C, 0x22] ++ ascii "challenge" ++ [0x22, 0x3A] := by
  decide +kernel
theorem preB_eq : preB = [0x2C, 0x22] ++ ascii "origin" ++ [0x22, 0x3A] := by decide +kernel
theorem preC_eq : preC = [0x2C, 0x22] ++ ascii "crossOrigin" ++ [0x22, 0x3A] ++
    [0x66, 0x61, 0x6C, 0x73, 0x65] := by decide +kernel

theorem plain_type : Plain (ascii "type") := by unfold Plain; decide +kernel
theorem plain_challenge : Plain (ascii "challenge") := by unfold Plain; decide +kernel
theorem plain_origin : Plain (ascii "origin") := by unfold Plain; decide +kernel
theorem plain_crossOrigin : Plain (ascii "crossOrigin") := by unfold Plain; decide +kernel
theorem plain_webauthn : Plain (ascii "webauthn.get") := by unfold Plain; decide +kernel

theorem limitedExpected_eq (challenge : List UInt8) (origin : List Nat) :
    limitedExpected challenge origin =
      preA ++ 0x22 :: base64url challenge ++ 0x22 :: preB ++ 0x22 ::
        origin.flatMap ccdChar ++ 0x22 :: preC := by
  simp only [limitedExpected, preA, preB, preC, ccdToString, ccd_base64url]
  simp

theorem run_chal (bs : List UInt8) (h : ∀ b ∈ bs, isB64 b = true) :
    runS true .chal bs = .chal := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [runS_cons]
    simp only [stepS, h b (by simp), ↓reduceIte]
    exact ih (fun x hx => h x (by simp [hx]))

theorem members_plain_key {g : Nat} {K V W : List UInt8} {val : Value} (hK : Plain K)
    (hKl : K.length < g + 1) (hV : skipWs V = V) (hv : value g V = some (val, W)) :
    members (g + 1) (0x22 :: (K ++ 0x22 :: 0x3A :: V)) =
      (membersAfter g W).map (fun p => ((K.map UInt8.toNat, val) :: p.1, p.2)) :=
  members_step (strBody_plain K hK _ _ hKl) (skipWs_of_not_ws (by decide)) (by rw [hV]; exact hv)

theorem membersAfter_comma (g : Nat) (Y : List UInt8) :
    membersAfter g (0x2C :: 0x22 :: Y) = members g (0x22 :: Y) := by
  simp [membersAfter, skipWs, isWs]

theorem value_plain {g : Nat} {Q W : List UInt8} (hQ : Plain Q) (hl : Q.length < g) :
    value g (0x22 :: (Q ++ 0x22 :: W)) = some (.str (Q.map UInt8.toNat), W) := by
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  rw [value_str, strBody_plain Q hQ W (g + 1) hl]; rfl

theorem value_false (g : Nat) (W : List UInt8) :
    value (g + 1) (0x66 :: 0x61 :: 0x6C :: 0x73 :: 0x65 :: W) = some (.bool false, W) := by
  simp [value]

theorem skipWs_quote (Y : List UInt8) : skipWs (0x22 :: Y) = 0x22 :: Y :=
  skipWs_of_not_ws (by decide)

theorem value_obj_quote (f : Nat) (Y : List UInt8) :
    value (f + 1) (0x7B :: 0x22 :: Y) = (members f (0x22 :: Y)).map (fun p => (.obj p.1, p.2)) := by
  rw [value_obj, skipWs_quote]
  split
  · next he => cases (List.cons.inj he).1
  · rfl

/-- The members the first four members of `limitedExpected` parse to. -/
def prefixMembers (challenge : List UInt8) (ous : List Nat) : List (List Nat × Value) :=
  [(key "type", .str (key "webauthn.get")),
   (key "challenge", .str (codePoints (base64url challenge))),
   (key "origin", .str ous),
   (key "crossOrigin", .bool false)]

theorem key_type : (ascii "type").map UInt8.toNat = key "type" := by decide +kernel
theorem key_webauthn : (ascii "webauthn.get").map UInt8.toNat = key "webauthn.get" := by
  decide +kernel
theorem key_challenge : (ascii "challenge").map UInt8.toNat = key "challenge" := by decide +kernel
theorem key_origin : (ascii "origin").map UInt8.toNat = key "origin" := by decide +kernel
theorem key_crossOrigin : (ascii "crossOrigin").map UInt8.toNat = key "crossOrigin" := by
  decide +kernel

theorem value_prefix (challenge body : List UInt8) (ous : List Nat) (rest r : List UInt8)
    (ms : List (List Nat × Value)) (g : Nat)
    (hg : (preA ++ 0x22 :: base64url challenge ++ 0x22 :: preB ++ 0x22 :: body ++ 0x22 :: preC ++
      rest).length ≤ g + 5)
    (horig : ∀ g', body.length < g' → strBody g' (body ++ 0x22 :: (preC ++ rest)) = some (ous, preC ++ rest))
    (htail : ∀ g', rest.length ≤ g' + r.length → membersAfter g' rest = some (ms, r)) :
    value (g + 6) (preA ++ 0x22 :: base64url challenge ++ 0x22 :: preB ++ 0x22 :: body ++ 0x22 ::
      preC ++ rest) = some (.obj (prefixMembers challenge ous ++ ms), r) := by
  have hb64 : Plain (base64url challenge) := fun b hb => isB64_plain (base64url_b64 challenge b hb)
  have lA : (ascii "type").length = 4 := by decide +kernel
  have lW : (ascii "webauthn.get").length = 12 := by decide +kernel
  have lC : (ascii "challenge").length = 9 := by decide +kernel
  have lO : (ascii "origin").length = 6 := by decide +kernel
  have lX : (ascii "crossOrigin").length = 11 := by decide +kernel
  rw [preA_eq, preB_eq, preC_eq] at hg ⊢
  rw [preC_eq] at horig
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
    List.length_cons, lA, lW, lC, lO, lX] at hg ⊢
  rw [value_obj_quote]
  -- type
  rw [members_plain_key plain_type (by omega) (skipWs_quote _) (value_plain plain_webauthn
    (by omega)), membersAfter_comma]
  -- challenge
  rw [members_plain_key plain_challenge (by omega) (skipWs_quote _) (value_plain hb64
    (by omega)), membersAfter_comma]
  -- origin
  have ho : value (g + 2) (0x22 :: (body ++ 0x22 :: 0x2C :: 0x22 :: (ascii "crossOrigin" ++
      0x22 :: 0x3A :: 0x66 :: 0x61 :: 0x6C :: 0x73 :: 0x65 :: rest))) =
      some (.str ous, 0x2C :: 0x22 :: (ascii "crossOrigin" ++
        0x22 :: 0x3A :: 0x66 :: 0x61 :: 0x6C :: 0x73 :: 0x65 :: rest)) := by
    rw [value_str]
    have := horig (g + 2) (by omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    rw [this]; rfl
  rw [members_plain_key plain_origin (by omega) (skipWs_quote _) ho, membersAfter_comma]
  -- crossOrigin
  rw [members_plain_key plain_crossOrigin (by omega) (by simp [skipWs, isWs]) (value_false _ _),
    htail (g + 1) (by omega)]
  simp [prefixMembers, key_type, key_webauthn, key_challenge, key_origin, key_crossOrigin,
    codePoints]

/-! ## Soundness of a run that ends in `done` -/

theorem reserved_type : ascii "type" ∈ reservedKeys := by decide +kernel
theorem reserved_challenge : ascii "challenge" ∈ reservedKeys := by decide +kernel
theorem reserved_origin : ascii "origin" ∈ reservedKeys := by decide +kernel
theorem reserved_crossOrigin : ascii "crossOrigin" ∈ reservedKeys := by decide +kernel
theorem reserved_topOrigin : ascii "topOrigin" ∈ reservedKeys := by decide +kernel
theorem key_topOrigin : (ascii "topOrigin").map UInt8.toNat = key "topOrigin" := by decide +kernel

theorem named_tail {ms : List (List Nat × Value)} (hok : TailOk ms) {w : List UInt8}
    (hw : w ∈ reservedKeys) : named ms (w.map UInt8.toNat) = [] := by
  simp only [named, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
  intro m hm he
  exact hok m hm _ hw he

theorem named_append (ms ms' : List (List Nat × Value)) (k : List Nat) :
    named (ms ++ ms') k = named ms k ++ named ms' k := by
  simp [named, List.filter_append]

/-- **Soundness, on the state machine.** A clientDataJSON on which the automaton gets from its
initial state to `done`, and which passes limited verification for an origin of code points, passes
`clientDataOk`. -/
theorem clientDataOk_of_reach (cdj challenge : List UInt8) (origin : List Nat)
    (horigin : ∀ c ∈ origin, c ≤ 0x10FFFF) (h : Reach (.seg ⟨0, by decide⟩) cdj)
    (hlim : limitedVerify cdj challenge origin = true) : clientDataOk cdj challenge origin = true := by
  have hlim' := hlim
  simp only [limitedVerify, Bool.and_eq_true, beq_iff_eq] at hlim'
  have hcdj : cdj = limitedExpected challenge origin ++
      cdj.drop (limitedExpected challenge origin).length := by
    conv => lhs; rw [← List.take_append_drop (limitedExpected challenge origin).length cdj]
    rw [hlim'.1]
  generalize cdj.drop (limitedExpected challenge origin).length = rest at hcdj
  rw [limitedExpected_eq] at hcdj
  have hbody : origin.flatMap ccdChar = origin.flatMap ccdChar := rfl
  generalize hb : origin.flatMap ccdChar = body at hcdj
  -- the automaton up to the origin string
  have h1 : Reach (.str .origin .normal) (body ++ 0x22 :: (preC ++ rest)) := by
    have e : cdj = (preA ++ [0x22]) ++ (base64url challenge ++ ([0x22] ++ ((preB ++ [0x22]) ++
        (body ++ 0x22 :: (preC ++ rest))))) := by
      rw [hcdj]; simp
    rw [Reach, e, runS_append, run_preA, runS_append, run_chal _ (base64url_b64 challenge),
      runS_append, runS_append,
      show runS true .chal [0x22] = .seg ⟨36, by decide⟩ from by decide, run_preB] at h
    exact h
  obtain ⟨us, r1, hstr, hl1, hr1⟩ := str_sound .origin _ h1
  obtain ⟨hus, hr1e⟩ := ccd_roundtrip origin horigin (preC ++ rest) _ us r1
    (by rw [hb]; exact hstr ((body ++ 0x22 :: (preC ++ rest)).length) (by omega))
  subst hus hr1e
  have h2 : Reach (.after .tl) rest := by
    have : Reach (.seg ⟨47, by decide⟩) (preC ++ rest) := hr1
    rwa [Reach, runS_append, run_preC] at this
  obtain ⟨ms, r, htail, -, hok, hdone⟩ := tail_sound rest h2
  have hr := reach_done hdone
  -- the parse
  have hv := value_prefix challenge body (origin.flatMap utf16) rest r ms (cdj.length - 5)
    (by rw [← hcdj]; omega)
    (fun g' hg' => hstr g' (by simp; omega)) htail
  have hpre : (preA ++ 0x22 :: base64url challenge ++ 0x22 :: preB ++ 0x22 :: body ++ 0x22 ::
      preC ++ rest) = cdj := by rw [hcdj]
  rw [hpre] at hv
  have hlen : 5 ≤ cdj.length := by
    rw [hcdj, preA_eq]; simp only [List.length_append, List.length_cons]; omega
  rw [show cdj.length - 5 + 6 = cdj.length + 1 by omega] at hv
  have hhead : skipWs cdj = cdj := by
    rw [hcdj, preA_eq]; exact skipWs_of_not_ws (by decide)
  have hparse : parse cdj = some (.obj (prefixMembers challenge (origin.flatMap utf16) ++ ms)) := by
    simp [parse, hhead, hv, hr]
  rw [clientDataOk, hlim, hparse]
  simp only [Bool.true_and, uniqueStr, uniqueBool, absent, named_append]
  rw [← key_type, named_tail hok reserved_type, ← key_challenge, named_tail hok reserved_challenge,
    ← key_origin, named_tail hok reserved_origin, ← key_crossOrigin,
    named_tail hok reserved_crossOrigin, ← key_topOrigin, named_tail hok reserved_topOrigin]
  rw [key_type, key_challenge, key_origin, key_crossOrigin, key_topOrigin]
  have k1 : (key "type" == key "type") = true := by decide
  have k2 : (key "type" == key "challenge") = false := by decide
  have k3 : (key "type" == key "origin") = false := by decide
  have k4 : (key "type" == key "crossOrigin") = false := by decide
  have k5 : (key "type" == key "topOrigin") = false := by decide
  have k6 : (key "challenge" == key "type") = false := by decide
  have k7 : (key "challenge" == key "challenge") = true := by decide
  have k8 : (key "challenge" == key "origin") = false := by decide
  have k9 : (key "challenge" == key "crossOrigin") = false := by decide
  have k10 : (key "challenge" == key "topOrigin") = false := by decide
  have k11 : (key "origin" == key "type") = false := by decide
  have k12 : (key "origin" == key "challenge") = false := by decide
  have k13 : (key "origin" == key "origin") = true := by decide
  have k14 : (key "origin" == key "crossOrigin") = false := by decide
  have k15 : (key "origin" == key "topOrigin") = false := by decide
  have k16 : (key "crossOrigin" == key "type") = false := by decide
  have k17 : (key "crossOrigin" == key "challenge") = false := by decide
  have k18 : (key "crossOrigin" == key "origin") = false := by decide
  have k19 : (key "crossOrigin" == key "crossOrigin") = true := by decide
  have k20 : (key "crossOrigin" == key "topOrigin") = false := by decide
  simp only [prefixMembers, named, List.filter_cons, List.filter_nil, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, ↓reduceIte,
    List.map_cons, List.map_nil, List.nil_append, List.append_nil]
  simp

end PanZk.Passkey.ClientDataDfa
