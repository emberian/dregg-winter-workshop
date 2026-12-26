-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Values

/-!
# `SolanaLift.LastProof.Sim` — the memory's run of the steps represents the run of the values

`sim`: where the memory `M` represents the values `σ` (`Rep I M σ`) and what they found holds, the steps taken on the memory (`Steps.Does`)
leave a memory that represents the steps run over the values (`runV`), and what those found holds, wherever every step found known what it
reads. Each step is one lemma: from `Rep` and the step's `need`, the step's `Pre`; from its `Post`, the new `Rep` and the new fact. What a
step does not write it keeps, and every write is in a room of the heap or in its first 128 bytes, so the elements and words known
elsewhere, the read-only data and the input stay as they were. The queries read only the transcript, the pool, the read-only data and the
input, where the memory is what `viewMem` says; the siblings they read together are as many as the places make them, so there is one count.
-/

namespace Dsig.LastProof.Multiproof

set_option autoImplicit false

section Count
variable {α : Type} (H : α → α → α)

/-- A level reads at most one sibling for each node of the row, and leaves no more nodes than it had. -/
theorem level_len : ∀ (row : List (Nat × α)) (aux : List α) (r : List (Nat × α)) (a : List α), level H row aux = some (r, a) →
    aux.length ≤ row.length + a.length ∧ r.length ≤ row.length
  | [], aux, r, a, h => by
    simp only [level, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | [(i, x)], aux, r, a, h => by
    cases aux with
    | nil => simp [level] at h
    | cons s aux =>
      simp only [level, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp <;> omega
  | (i, x) :: (j, y) :: rest, aux, r, a, h => by
    simp only [level] at h
    by_cases hc : i % 2 = 0 ∧ j = i + 1
    · rw [ite_eq_left hc] at h
      cases hl : level H rest aux with
      | none => rw [hl] at h; simp at h
      | some ra =>
        obtain ⟨r', a'⟩ := ra
        rw [hl] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := level_len rest aux r' a' hl
        simp only [List.length_cons]
        omega
    · rw [ite_eq_right hc] at h
      cases aux with
      | nil => simp at h
      | cons s aux =>
        dsimp only at h
        cases hl : level H ((j, y) :: rest) aux with
        | none => rw [hl] at h; simp at h
        | some ra =>
          obtain ⟨r', a'⟩ := ra
          rw [hl] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := level_len ((j, y) :: rest) aux r' a' hl
          simp only [List.length_cons] at this ⊢
          omega

theorem levels_len : ∀ (m : Nat) (row : List (Nat × α)) (aux : List α) (top : List (Nat × α)) (rest : List α),
    levels H m row aux = some (top, rest) → aux.length ≤ m * row.length + rest.length ∧ top.length ≤ row.length
  | 0, row, aux, top, rest, h => by
    simp only [levels, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | m + 1, row, aux, top, rest, h => by
    rw [levels] at h
    cases hl : level H row aux with
    | none => rw [hl] at h; simp at h
    | some ra =>
      obtain ⟨r, a⟩ := ra
      rw [hl] at h
      simp only [Option.bind_some] at h
      obtain ⟨h1, h2⟩ := level_len H row aux r a hl
      obtain ⟨h3, h4⟩ := levels_len m r a top rest h
      have : m * r.length ≤ m * row.length := Nat.mul_le_mul_left m h2
      rw [Nat.succ_mul]
      omega

theorem level_append : ∀ (row : List (Nat × α)) (aux : List α) (r : List (Nat × α)) (a more : List α),
    level H row aux = some (r, a) → level H row (aux ++ more) = some (r, a ++ more)
  | [], aux, r, a, more, h => by
    simp only [level, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | [(i, x)], aux, r, a, more, h => by
    cases aux with
    | nil => simp [level] at h
    | cons s aux =>
      simp only [level, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [level]
  | (i, x) :: (j, y) :: rest, aux, r, a, more, h => by
    simp only [level] at h ⊢
    by_cases hc : i % 2 = 0 ∧ j = i + 1
    · rw [ite_eq_left hc] at h ⊢
      cases hl : level H rest aux with
      | none => rw [hl] at h; simp at h
      | some ra =>
        obtain ⟨r', a'⟩ := ra
        rw [hl] at h
        rw [level_append rest aux r' a' more hl]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hc] at h ⊢
      cases aux with
      | nil => simp at h
      | cons s aux =>
        rw [List.cons_append]
        dsimp only at h ⊢
        cases hl : level H ((j, y) :: rest) aux with
        | none => rw [hl] at h; simp at h
        | some ra =>
          obtain ⟨r', a'⟩ := ra
          rw [hl] at h
          rw [level_append ((j, y) :: rest) aux r' a' more hl]
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl⟩

theorem levels_append : ∀ (m : Nat) (row : List (Nat × α)) (aux : List α) (top : List (Nat × α)) (rest more : List α),
    levels H m row aux = some (top, rest) → levels H m row (aux ++ more) = some (top, rest ++ more)
  | 0, row, aux, top, rest, more, h => by
    simp only [levels, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | m + 1, row, aux, top, rest, more, h => by
    rw [levels] at h ⊢
    cases hl : level H row aux with
    | none => rw [hl] at h; simp at h
    | some ra =>
      obtain ⟨r, a⟩ := ra
      rw [hl] at h
      rw [level_append H row aux r a more hl]
      simp only [Option.bind_some] at h ⊢
      exact levels_append m r a top rest more h

variable [DecidableEq α]

/-- An accepted opening reads at most `m` siblings for each row. -/
theorem opened_len {cap : List α} {b m : Nat} {drawn : List Nat} {rows : List (Row α)} {aux rest : List α}
    (h : opened H cap b m drawn rows aux = some rest) : aux.length ≤ m * rows.length + rest.length := by
  unfold opened at h
  split at h
  · split at h
    · rename_i top rest' hl
      split at h
      · have := (levels_len H m _ aux top rest' hl).1
        cases h
        simpa using this
      · simp at h
    · simp at h
  · simp at h

/-- What an opening reads does not depend on what comes after it. -/
theorem opened_append {cap : List α} {b m : Nat} {drawn : List Nat} {rows : List (Row α)} {aux rest : List α} (more : List α)
    (h : opened H cap b m drawn rows aux = some rest) : opened H cap b m drawn rows (aux ++ more) = some (rest ++ more) := by
  unfold opened at h ⊢
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    split at h
    · rename_i top rest' hl
      rw [levels_append H m _ aux top rest' more hl]
      dsimp only
      split at h
      · rename_i hcap
        rw [ite_eq_left hcap]
        cases h
        rfl
      · simp at h
    · simp at h
  · simp at h

end Count

end Dsig.LastProof.Multiproof

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

/-- Arithmetic on the program's fixed places. -/
macro "lits" : tactic => `(tactic| ((try simp only [heap, slices, pool, state, input, accountData] at *) <;> omega))

/-! ## Addresses -/

theorem adr_toNat_add {x k : Nat} (h : x + k < 2 ^ 64) : (adr x + UInt64.ofNat k).toNat = x + k := by
  rw [← UInt64.ofNat_add]; exact toNat_adr h


theorem heap_lit : adr heap = 0x300000000 := rfl

/-- The `w` bytes at `x` are outside the `n` at `a`, where the two do not meet and neither passes the end of the addresses. -/
theorem not_within {a n x w k : Nat} (ha : a + n ≤ 2 ^ 64) (hx : x + w ≤ 2 ^ 64) (h : x + w ≤ a ∨ a + n ≤ x) (hk : k < w) :
    ¬ Within a n (adr x + UInt64.ofNat k) := by
  unfold Within
  intro hw
  rcases Nat.eq_zero_or_pos n with e | hn
  · omega
  rw [sub_toNat, adr_toNat_add (by omega), toNat_adr (by omega)] at hw
  split at hw <;> omega

/-- A region in the heap's part of the addresses holds only addresses there. -/
theorem within_heap {a n : Nat} {z : UInt64} (ha : heap ≤ a) (hn : a + n ≤ input) (h : Within a n z) :
    heap ≤ z.toNat ∧ z.toNat < input := by
  unfold Within at h
  simp only [heap, input] at ha hn ⊢
  rw [sub_toNat, toNat_adr (by omega)] at h
  have := z.toNat_lt
  split at h <;> omega

theorem notStack {x k : Nat} (hx : 0x300000000 ≤ x) (hk : x + k < 2 ^ 64) : ¬ InStack (adr x + UInt64.ofNat k) := by
  unfold InStack; rw [adr_toNat_add hk]; omega

theorem notStack_fixed {z : UInt64} (hz : z.toNat < 0x200000000 ∨ input ≤ z.toNat) : ¬ InStack z := by
  unfold InStack; simp only [input] at hz; omega

/-- Bytes of the heap's rooms are apart from the transcript, the slices and the pool. -/
theorem heap_apart {x w a n k : Nat} (hx : heap + 128 ≤ x) (hw : x + w ≤ 2 ^ 64) (ha : a + n ≤ heap + 128) (hk : k < w) :
    ¬ Within a n (adr x + UInt64.ofNat k) :=
  not_within (by simp only [heap] at ha; omega) hw (.inr (by omega)) hk

/-! ## Bytes, elements and words -/

theorem cOf_eq (i : Nat) : ∃ c, c ≤ 20 ∧ cOf i = UInt64.ofNat c := by
  unfold cOf
  split
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨12, by decide, rfl⟩
  · exact ⟨16, by decide, rfl⟩
  · exact ⟨20, by decide, rfl⟩

theorem plus_lit (A : UInt64) (c j : Nat) : A + UInt64.ofNat c + UInt64.ofNat j = A + UInt64.ofNat (c + j) := by
  rw [UInt64.ofNat_add, UInt64.add_assoc]

/-- The words of an element are read from its 24 bytes alone, wherever they are. -/
theorem wd_bytes {M M' : Bytes} {A B : UInt64} (h : ∀ k, k < 24 → M (A + UInt64.ofNat k) = M' (B + UInt64.ofNat k)) (i : Nat) :
    wd M A i = wd M' B i := by
  obtain ⟨c, hc, e⟩ := cOf_eq i
  unfold wd get32
  rw [e]
  have g : ∀ j, j < 4 → M (A + UInt64.ofNat c + UInt64.ofNat j) = M' (B + UInt64.ofNat c + UInt64.ofNat j) := fun j hj => by
    rw [plus_lit, plus_lit]; exact h _ (by omega)
  have g0 := g 0 (by decide)
  have g1 : M (A + UInt64.ofNat c + 1) = M' (B + UInt64.ofNat c + 1) := g 1 (by decide)
  have g2 : M (A + UInt64.ofNat c + 2) = M' (B + UInt64.ofNat c + 2) := g 2 (by decide)
  have g3 : M (A + UInt64.ofNat c + 3) = M' (B + UInt64.ofNat c + 3) := g 3 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, UInt64.add_zero] at g0
  rw [g0, g1, g2, g3]

theorem elt_bytes {M M' : Bytes} {a b : Nat} (h : ∀ k, k < 24 → M (adr a + UInt64.ofNat k) = M' (adr b + UInt64.ofNat k)) :
    elt M a = elt M' b := by
  unfold elt eltAt; congr 1; funext i; exact wd_bytes h i

theorem canon_bytes {M M' : Bytes} {a b : Nat} (h : ∀ k, k < 24 → M (adr a + UInt64.ofNat k) = M' (adr b + UInt64.ofNat k))
    (c : canonAt M a) : canonAt M' b := by
  unfold canonAt Canon at *
  intro i hi
  rw [← wd_bytes h i]
  exact c i hi

theorem get64_bytes {M M' : Bytes} {A : UInt64} (h : ∀ k, k < 8 → M (A + UInt64.ofNat k) = M' (A + UInt64.ofNat k)) :
    get64 M A = get64 M' A := by
  apply get64_congr
  intro i hi
  have := h i.toNat (by have := UInt64.lt_iff_toNat_lt.mp hi; simpa using this)
  rwa [UInt64.ofNat_toNat] at this

/-- Byte `k` of a word read. -/
theorem byte_of_get64 (b : Bytes) (a : UInt64) {k : Nat} (hk : k < 8) :
    (get64 b a >>> UInt64.ofNat (8 * k)).toUInt8 = b (a + UInt64.ofNat k) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : (UInt64.ofNat (8 * k)).toBitVec.toNat = 8 * k := by
    show (UInt64.ofNat (8 * k)).toNat = 8 * k
    rw [UInt64.toNat_ofNat']; omega
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight, BitVec.toNat_umod, e, show (64 : BitVec 64).toNat = 64 from rfl,
    Nat.mod_eq_of_lt (by omega : 8 * k < 64), get64_bit b a hk hi]
  simp [hi]

theorem foldl_congr2 {α β : Type} {f g : α → β → α} : ∀ (l : List β) {x y : α}, x = y → (∀ a b, b ∈ l → f a b = g a b) →
    l.foldl f x = l.foldl g y
  | [], _, _, e, _ => e
  | b :: l, x, y, e, h => by
    rw [List.foldl_cons, List.foldl_cons, e, h y b List.mem_cons_self]
    exact foldl_congr2 l rfl fun a c hc => h a c (List.mem_cons_of_mem _ hc)

/-! ## The values -/

theorem Rep.need {I M : Bytes} {σ : VSt} (R : Rep I M σ) (p : Prop) : Rep I M (σ.need p) := ⟨R.elts, R.wds, R.dig, R.pool, R.fixed⟩
theorem Rep.fact {I M : Bytes} {σ : VSt} (R : Rep I M σ) (p : Prop) : Rep I M (σ.fact p) := ⟨R.elts, R.wds, R.dig, R.pool, R.fixed⟩

/-- A known element is the memory's, canonical, in the heap's rooms or the input. -/
theorem Rep.has {I M : Bytes} {σ : VSt} (R : Rep I M σ) {a : Nat} (h : σ.has a) :
    canonAt M a ∧ σ.val a = elt M a ∧ Ok24 a ∧ heap + 128 ≤ a := by
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨c, ev, o, hh⟩ := R.elts a v e
  refine ⟨c, ?_, o, hh⟩
  unfold VSt.val; rw [e, ev]; rfl

theorem room_ok24 {d n : Nat} (h : Room d n) (hn : 24 ≤ n) : Ok24 d := by
  unfold Room at h; unfold Ok24; simp only [heap, input] at h; omega

theorem put_elts {σ : VSt} {d x : Nat} {u v : Ext} (h : (σ.put d u).elts x = some v) :
    (x = d ∧ v = u) ∨ (σ.elts x = some v ∧ SepN x d) := by
  simp only [VSt.put] at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · exact .inr ⟨h, by assumption⟩
    · cases h

theorem put_wds {σ : VSt} {d x w : Nat} {u : Ext} (h : (σ.put d u).wds x = some w) : σ.wds x = some w ∧ (x + 8 ≤ d ∨ d + 24 ≤ x) := by
  simp only [VSt.put] at h
  split at h
  · exact ⟨h, by assumption⟩
  · cases h

theorem putMany_elts {σ : VSt} {t n x : Nat} {f : Nat → Ext} {v : Ext} (h : (σ.putMany t n f).elts x = some v) :
    (∃ j, j < n ∧ x = t + 24 * j ∧ v = f j) ∨ (σ.elts x = some v ∧ (x + 24 ≤ t ∨ t + 24 * n ≤ x)) := by
  simp only [VSt.putMany] at h
  split at h
  · rename_i hx
    cases h
    exact .inl ⟨(x - t) / 24, by omega, by omega, rfl⟩
  · split at h
    · exact .inr ⟨h, by assumption⟩
    · cases h

theorem putMany_wds {σ : VSt} {t n x w : Nat} {f : Nat → Ext} (h : (σ.putMany t n f).wds x = some w) :
    σ.wds x = some w ∧ (x + 8 ≤ t ∨ t + 24 * n ≤ x) := by
  simp only [VSt.putMany] at h
  split at h
  · exact ⟨h, by assumption⟩
  · cases h

theorem clear_elts {σ : VSt} {a n x : Nat} {v : Ext} (h : (σ.clear a n).elts x = some v) :
    σ.elts x = some v ∧ (x + 24 ≤ a ∨ a + n ≤ x) := by
  simp only [VSt.clear] at h
  split at h
  · exact ⟨h, by assumption⟩
  · cases h

theorem clear_wds {σ : VSt} {a n x w : Nat} (h : (σ.clear a n).wds x = some w) : σ.wds x = some w ∧ (x + 8 ≤ a ∨ a + n ≤ x) := by
  simp only [VSt.clear] at h
  split at h
  · exact ⟨h, by assumption⟩
  · cases h

theorem putWords_elts {σ : VSt} {t n x : Nat} {f : Nat → Nat} {v : Ext} (h : (σ.putWords t n f).elts x = some v) :
    σ.elts x = some v ∧ (x + 24 ≤ t ∨ t + 8 * n ≤ x) := clear_elts h

theorem putWords_wds {σ : VSt} {t n x w : Nat} {f : Nat → Nat} (h : (σ.putWords t n f).wds x = some w) :
    (∃ j, j < n ∧ x = t + 8 * j ∧ w = f j) ∨ (σ.wds x = some w ∧ (x + 8 ≤ t ∨ t + 8 * n ≤ x)) := by
  simp only [VSt.putWords] at h
  split at h
  · rename_i hx
    cases h
    exact .inl ⟨(x - t) / 8, by omega, by omega, rfl⟩
  · split at h
    · exact .inr ⟨h, by assumption⟩
    · cases h

/-! ## The frame -/

theorem keeps_at {M M' : Bytes} {out : UInt64 → Prop} (hk : Keeps M M' out) {x w : Nat} (hx : 0x300000000 ≤ x) (hw : x + w ≤ 2 ^ 64)
    (ho : ∀ k, k < w → ¬ out (adr x + UInt64.ofNat k)) : ∀ k, k < w → M (adr x + UInt64.ofNat k) = M' (adr x + UInt64.ofNat k) :=
  fun k hk' => (hk _ (notStack hx (by omega)) (ho k hk')).symm

/-- **The frame.** What a step leaves represents the new values where each element and word known after it is either known before and
outside what the step wrote, or what the step wrote, and the transcript and the pool are the new ones. -/
theorem rep_frame {I M M' : Bytes} {σ σ' : VSt} (R : Rep I M σ) {out : UInt64 → Prop} (hk : Keeps M M' out)
    (hout : ∀ z, out z → heap ≤ z.toNat ∧ z.toNat < input)
    (he : ∀ x v, σ'.elts x = some v → (σ.elts x = some v ∧ ∀ k, k < 24 → ¬ out (adr x + UInt64.ofNat k)) ∨
      (canonAt M' x ∧ elt M' x = v ∧ Ok24 x ∧ heap + 128 ≤ x))
    (hw : ∀ x w, σ'.wds x = some w → (σ.wds x = some w ∧ ∀ k, k < 8 → ¬ out (adr x + UInt64.ofNat k)) ∨
      ((get64 M' (adr x)).toNat = w ∧ heap + 128 ≤ x ∧ x + 8 ≤ input))
    (hd : digestAt M' = σ'.dig) (hp : (get64 M' (adr pool)).toNat = σ'.pool) : Rep I M' σ' where
  elts x v h := by
    rcases he x v h with ⟨h0, ho⟩ | n
    · obtain ⟨c, e, o, hh⟩ := R.elts x v h0
      have b := keeps_at hk o.1 o.2 ho
      exact ⟨canon_bytes b c, by rw [← elt_bytes b]; exact e, o, hh⟩
    · exact n
  wds x w h := by
    rcases hw x w h with ⟨h0, ho⟩ | n
    · obtain ⟨e, h1, h2⟩ := R.wds x w h0
      have b := keeps_at hk (x := x) (w := 8) (by simp only [heap] at h1; omega) (by simp only [input] at h2; omega) ho
      exact ⟨by rw [← get64_bytes b]; exact e, h1, h2⟩
    · exact n
  dig := hd
  pool := hp
  fixed z hz := by
    rw [hk z (notStack_fixed hz) (fun o => by have := hout z o; simp only [heap, input] at this hz; omega)]
    exact R.fixed z hz

theorem dig_keep {M M' : Bytes} {out : UInt64 → Prop} (hk : Keeps M M' out) (ho : ∀ k, k < 32 → ¬ out (adr heap + UInt64.ofNat k)) :
    digestAt M' = digestAt M := by
  unfold digestAt
  apply bytesAt_congr
  intro j hj
  exact hk _ (notStack (x := heap) (by simp [heap]) (by simp only [heap]; omega)) (ho j hj)

theorem pool_keep {M M' : Bytes} {out : UInt64 → Prop} (hk : Keeps M M' out) (ho : ∀ k, k < 8 → ¬ out (adr pool + UInt64.ofNat k)) :
    get64 M' (adr pool) = get64 M (adr pool) :=
  (get64_bytes (keeps_at hk (x := pool) (w := 8) (by simp [pool, heap]) (by simp only [pool, heap]; omega) ho)).symm

/-- A write in a room of the heap. -/
theorem rep_room {I M M' : Bytes} {σ σ' : VSt} (R : Rep I M σ) {a n : Nat} (hr : Room a n) (hk : Keeps M M' (Within a n))
    (he : ∀ x v, σ'.elts x = some v → (σ.elts x = some v ∧ (x + 24 ≤ a ∨ a + n ≤ x)) ∨
      (canonAt M' x ∧ elt M' x = v ∧ Ok24 x ∧ heap + 128 ≤ x))
    (hw : ∀ x w, σ'.wds x = some w → σ.wds x = some w ∧ (x + 8 ≤ a ∨ a + n ≤ x))
    (hd : σ'.dig = σ.dig) (hp : σ'.pool = σ.pool) : Rep I M' σ' := by
  unfold Room at hr
  have han : a + n ≤ 2 ^ 64 := by simp only [input] at hr; omega
  refine rep_frame R hk (fun z h => within_heap (by omega) hr.2 h) ?_ ?_ ?_ ?_
  · intro x v h
    rcases he x v h with ⟨h0, hs⟩ | n
    · exact .inl ⟨h0, fun k hk' => not_within han (R.elts x v h0).2.2.1.2 hs hk'⟩
    · exact .inr n
  · intro x w h
    obtain ⟨h0, hs⟩ := hw x w h
    have := (R.wds x w h0).2.2
    exact .inl ⟨h0, fun k hk' => not_within han (by simp only [input] at this; omega) hs hk'⟩
  · rw [hd, dig_keep hk (fun k hk' => not_within han (by simp only [heap]; omega) (.inl (by simp only [heap] at hr ⊢; omega)) hk')]
    exact R.dig
  · rw [hp, pool_keep hk (fun k hk' => not_within han (by simp only [pool, heap]; omega)
      (.inl (by simp only [pool, heap] at hr ⊢; omega)) hk')]
    exact R.pool

/-- One element written in a room. -/
theorem rep_put {I M M' : Bytes} {σ : VSt} (R : Rep I M σ) {d : Nat} {v : Ext} (hr : Room d 24) (hk : Keeps M M' (Within d 24))
    (c : canonAt M' d) (e : elt M' d = v) : Rep I M' (σ.put d v) := by
  refine rep_room R hr hk (fun x u h => ?_) (fun x w h => put_wds h) rfl rfl
  rcases put_elts h with ⟨rfl, rfl⟩ | ⟨h0, hs⟩
  · exact .inr ⟨c, e, room_ok24 hr (by decide), hr.1⟩
  · exact .inl ⟨h0, hs⟩

/-- `n` elements written in a room. -/
theorem rep_putMany {I M M' : Bytes} {σ : VSt} (R : Rep I M σ) {t n : Nat} {f : Nat → Ext} (hr : Room t (24 * n))
    (hk : Keeps M M' (Within t (24 * n))) (hv : ∀ j, j < n → canonAt M' (t + 24 * j) ∧ elt M' (t + 24 * j) = f j) :
    Rep I M' (σ.putMany t n f) := by
  refine rep_room R hr hk (fun x u h => ?_) (fun x w h => putMany_wds h) rfl rfl
  rcases putMany_elts h with ⟨j, hj, rfl, rfl⟩ | ⟨h0, hs⟩
  · obtain ⟨c, e⟩ := hv j hj
    unfold Room at hr
    exact .inr ⟨c, e, by unfold Ok24; simp only [heap, input] at hr ⊢; omega, by omega⟩
  · exact .inl ⟨h0, hs⟩

/-! ## What the functions compute, from what they read -/

theorem shiftFold_congr {S U D S' U' D' : Nat → Ext} (amount : Nat) (f : Ext × Ext) : ∀ n,
    (∀ i, i < n → S i = S' i ∧ U i = U' i ∧ D i = D' i) → shiftFold S U D amount n f = shiftFold S' U' D' amount n f
  | 0, _ => rfl
  | n + 1, h => by
    simp only [shiftFold]
    rw [shiftFold_congr amount f n (fun i hi => h i (by omega))]
    obtain ⟨e1, e2, e3⟩ := h n (by omega)
    rw [e1, e2, e3]

theorem eqPowVal_congr (y : Nat) {P Q P' Q' : Nat → Ext} {C C' : Nat → Nat → Ext} (rem nb : Nat)
    (hp : ∀ i, i < rem → P i = P' i ∧ Q i = Q' i) (hc : ∀ j m, j < nb → m < 8 → C j m = C' j m) :
    eqPowVal y P Q C rem nb = eqPowVal y P' Q' C' rem nb := by
  unfold eqPowVal
  dsimp only
  refine foldl_congr2 _ (foldl_congr2 _ rfl fun a i hi => ?_) fun a j hj => ?_
  · obtain ⟨e1, e2⟩ := hp i (List.mem_range.mp hi)
    rw [e1, e2]
  · exact congrArg (CommRingOps.mul a) (sumTo_congr 8 fun m hm => by rw [hc j m (List.mem_range.mp hj) hm])

/-! ## The transcript seen as values -/

theorem memOfDigest_at (d : List UInt8) {k : Nat} (hk : k < 32) : memOfDigest d (0x300000000 + UInt64.ofNat k) = d.getD k 0 := by
  unfold memOfDigest
  have e : (0x300000000 : UInt64) + UInt64.ofNat k - adr heap = UInt64.ofNat k := by
    rw [heap_lit, UInt64.add_comm, UInt64.add_sub_cancel]
  rw [e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), if_pos hk]

theorem digest_length (M : Bytes) : (digestAt M).length = 32 := bytesAt_length _ _ _

theorem digestAt_memOf (d : List UInt8) (hd : d.length = 32) : digestAt (memOfDigest d) = d := by
  apply List.ext_getElem
  · rw [digest_length, hd]
  · intro i h1 h2
    have hi : i < 32 := by rw [digest_length] at h1; exact h1
    have := bytesAt_getD (memOfDigest d) 0x300000000 32 i hi
    rw [memOfDigest_at d hi] at this
    have h1' : i < (bytesAt (memOfDigest d) 0x300000000 32).length := h1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h1', Option.getD_some] at this
    exact this

theorem coinOf_eq {I M : Bytes} {σ : VSt} (R : Rep I M σ) : coinOf σ.dig = coinAt M := by
  unfold coinOf
  apply coinAt_of_digest
  rw [digestAt_memOf _ (by rw [← R.dig, digest_length]), R.dig]

/-- The first word of the transcript, read from the digest. -/
theorem state_word {I M : Bytes} {σ : VSt} (R : Rep I M σ) : get64 (memOfDigest σ.dig) (adr state) = get64 M (adr state) := by
  apply get64_bytes
  intro k hk
  show memOfDigest σ.dig (0x300000000 + UInt64.ofNat k) = M (0x300000000 + UInt64.ofNat k)
  rw [memOfDigest_at _ (by omega), ← R.dig]
  exact bytesAt_getD _ _ _ _ (by omega)

theorem bytesAt_add (b : Bytes) (a : UInt64) (n m : Nat) :
    bytesAt b a (n + m) = bytesAt b a n ++ bytesAt b (a + UInt64.ofNat n) m := by
  unfold bytesAt
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, UInt64.ofNat_add, UInt64.add_assoc]

theorem bytes_of_word {M : Bytes} {A w : UInt64} (h : get64 M A = w) :
    bytesAt M A 8 = (List.range 8).map fun k => (w >>> (8 * k).toUInt64).toUInt8 := by
  unfold bytesAt
  apply List.map_congr_left
  intro k hk
  rw [← h, show (8 * k).toUInt64 = UInt64.ofNat (8 * k) from rfl, byte_of_get64 M A (List.mem_range.mp hk)]

/-- Four words written at the transcript are its digest. -/
theorem digest_of_words {M : Bytes} (ws : List UInt64) (hl : ws.length = 4)
    (h : ∀ j, j < ws.length → get64 M (adr (state + 8 * j)) = ws[j]!) : digestAt M = wordsBytes ws := by
  match ws, hl with
  | [w0, w1, w2, w3], _ =>
    have e0 : get64 M 0x300000000 = w0 := h 0 (by simp)
    have e1 : get64 M (0x300000000 + UInt64.ofNat 8) = w1 := h 1 (by simp)
    have e2 : get64 M (0x300000000 + UInt64.ofNat 8 + UInt64.ofNat 8) = w2 := h 2 (by simp)
    have e3 : get64 M (0x300000000 + UInt64.ofNat 8 + UInt64.ofNat 8 + UInt64.ofNat 8) = w3 := h 3 (by simp)
    unfold digestAt
    rw [show (32 : Nat) = 8 + 8 + 8 + 8 from rfl, bytesAt_add, bytesAt_add, bytesAt_add, UInt64.ofNat_add, UInt64.ofNat_add,
      ← UInt64.add_assoc, ← UInt64.add_assoc, UInt64.ofNat_add, ← UInt64.add_assoc]
    simp only [wordsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [bytes_of_word e0, bytes_of_word e1, bytes_of_word e2, bytes_of_word e3]

/-! ## The steps that write an element -/

section Steps
variable {E : Env} {I M M' : Bytes} {σ : VSt}

theorem fop_val_congr (o : FOp) {x y : Ext} (a b : Ext) (h : o = .mulAdd → x = y) : o.val x a b = o.val y a b := by
  cases o
  · rfl
  · rw [h rfl]
  · rfl
  · rfl

theorem sim_op (o : FOp) (d a b : Nat) (h : Step.Holds E (.op o d a b) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.op o d a b) σ).ok) : Rep I M' (Step.val1 E I (.op o d a b) σ) ∧ (Step.val1 E I (.op o d a b) σ).facts := by
  obtain ⟨-, hr, ha, hb, hd, sa, sb⟩ := ok
  obtain ⟨ca, va, oa, -⟩ := R.has ha
  obtain ⟨cb, vb, ob, -⟩ := R.has hb
  obtain ⟨c', e', k'⟩ := h ⟨room_ok24 hr (by decide), oa, ob, ca, cb, fun e => (R.has (hd e)).1, sa, sb⟩
  refine ⟨rep_put (R.need _) hr k' c' ?_, F⟩
  rw [e', va, vb]
  exact fop_val_congr o _ _ fun e => ((R.has (hd e)).2.1).symm

theorem sim_round (f deg claim cs z : Nat) (h : Step.Holds E (.round f deg claim cs z) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.round f deg claim cs z) σ).ok) :
    Rep I M' (Step.val1 E I (.round f deg claim cs z) σ) ∧ (Step.val1 E I (.round f deg claim cs z) σ).facts := by
  obtain ⟨-, hdeg, hdeg2, hr, hc, hz, hne, hs, hcs⟩ := ok
  obtain ⟨cc, vc, oc, -⟩ := R.has hc
  obtain ⟨cz, vz, oz, -⟩ := R.has hz
  obtain ⟨c', e', k'⟩ := h ⟨hdeg, hdeg2, oc, oz, cc, cz, hne, hs, fun j hj =>
    ⟨(R.has (hcs j hj).1).2.2.1, (R.has (hcs j hj).1).1, (hcs j hj).2.1, (hcs j hj).2.2⟩⟩
  refine ⟨rep_put (R.need _) hr k' c' ?_, F⟩
  rw [e', vc, vz]
  exact roundVal_congr _ _ hdeg fun j hj => ((R.has (hcs j hj).1).2.1).symm

theorem fixed_input {I M : Bytes} {σ : VSt} (R : Rep I M σ) {a k : Nat} (ha : input ≤ a) (hk : a + k < 2 ^ 64) :
    M (adr a + UInt64.ofNat k) = I (adr a + UInt64.ofNat k) :=
  R.fixed _ (.inr (by rw [adr_toNat_add hk]; omega))

theorem sim_word (d a powers : Nat) (h : Step.Holds E (.word d a powers) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.word d a powers) σ).ok) :
    Rep I M' (Step.val1 E I (.word d a powers) σ) ∧ (Step.val1 E I (.word d a powers) σ).facts := by
  obtain ⟨-, hr, ha, ha8, hp⟩ := ok
  obtain ⟨c', e', k'⟩ := h ⟨room_ok24 hr (by decide), ha8, by simp only [input] at ha; omega,
    fun j hj => ⟨(R.has (hp j hj)).2.2.1, (R.has (hp j hj)).1⟩⟩
  refine ⟨rep_put (R.need _) hr k' c' ?_, F⟩
  rw [e', get64_bytes (fun k hk => fixed_input R ha (by omega))]
  exact sumTo_congr 64 fun j hj => by rw [(R.has (hp j hj)).2.1]

theorem sim_number (d v : Nat) (h : Step.Holds E (.number d v) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.number d v) σ).ok) :
    Rep I M' (Step.val1 E I (.number d v) σ) ∧ (Step.val1 E I (.number d v) σ).facts := by
  obtain ⟨-, hr, hv⟩ := ok
  obtain ⟨c', e', k'⟩ := h ⟨room_ok24 hr (by decide), hv⟩
  exact ⟨rep_put (R.need _) hr k' c' e', F⟩

theorem sim_copy (d a : Nat) (h : Step.Holds E (.copy d a) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.copy d a) σ).ok) :
    Rep I M' (Step.val1 E I (.copy d a) σ) ∧ (Step.val1 E I (.copy d a) σ).facts := by
  obtain ⟨-, hr, ha, hs⟩ := ok
  obtain ⟨ca, va, oa, -⟩ := R.has ha
  obtain ⟨hb, k'⟩ := h ⟨room_ok24 hr (by decide), oa, hs⟩
  have hb' : ∀ k, k < 24 → M (adr a + UInt64.ofNat k) = M' (adr d + UInt64.ofNat k) := fun k hk => (hb k hk).symm
  exact ⟨rep_put (R.need _) hr k' (canon_bytes hb' ca) (by rw [va]; exact (elt_bytes hb').symm), F⟩

theorem sim_challenge (d : Nat) (h : Step.Holds E (.challenge d) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.challenge d) σ).ok) :
    Rep I M' (Step.val1 E I (.challenge d) σ) ∧ (Step.val1 E I (.challenge d) σ).facts := by
  obtain ⟨-, hr⟩ := ok
  obtain ⟨c', e', k'⟩ := h ⟨room_ok24 hr (by decide), by unfold Room at hr; omega⟩
  exact ⟨rep_put (R.need _) hr k' c' (by rw [e', coinOf_eq R]), F⟩

theorem sim_eqTable (t x count : Nat) (h : Step.Holds E (.eqTable t x count) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.eqTable t x count) σ).ok) :
    Rep I M' (Step.val1 E I (.eqTable t x count) σ) ∧ (Step.val1 E I (.eqTable t x count) σ).facts := by
  obtain ⟨-, hr, h1, h2, hs, hx⟩ := ok
  have hr' := hr
  unfold Room at hr'
  obtain ⟨hv, k'⟩ := h ⟨h1, h2, by simp only [heap] at hr'; omega, by simp only [input] at hr'; omega, hs,
    fun j hj => ⟨(R.has (hx j hj)).2.2.1, (R.has (hx j hj)).1⟩⟩
  refine ⟨rep_putMany (R.need _) hr k' fun j hj => ⟨(hv j hj).1, ?_⟩, F⟩
  rw [(hv j hj).2]
  congr 1
  exact List.map_congr_left fun i hi => ((R.has (hx i (List.mem_range.mp hi))).2.1).symm

theorem sim_monomials (t x count : Nat) (h : Step.Holds E (.monomials t x count) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.monomials t x count) σ).ok) :
    Rep I M' (Step.val1 E I (.monomials t x count) σ) ∧ (Step.val1 E I (.monomials t x count) σ).facts := by
  obtain ⟨-, hr, h1, h2, hs, hx⟩ := ok
  have hr' := hr
  unfold Room at hr'
  obtain ⟨hv, k'⟩ := h ⟨h1, h2, by simp only [heap] at hr'; omega, by simp only [input] at hr'; omega, hs,
    fun j hj => ⟨(R.has (hx j hj)).2.2.1, (R.has (hx j hj)).1⟩⟩
  refine ⟨rep_putMany (R.need _) hr k' fun j hj => ⟨(hv j hj).1, ?_⟩, F⟩
  rw [(hv j hj).2]
  congr 1
  exact List.map_congr_left fun i hi => ((R.has (hx i (List.mem_range.mp hi))).2.1).symm

theorem sim_dot (d a b count : Nat) (h : Step.Holds E (.dot d a b count) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.dot d a b count) σ).ok) :
    Rep I M' (Step.val1 E I (.dot d a b count) σ) ∧ (Step.val1 E I (.dot d a b count) σ).facts := by
  obtain ⟨-, hr, h1, h2, hx⟩ := ok
  obtain ⟨c', e', k'⟩ := h ⟨h1, h2, room_ok24 hr (by decide), fun j hj =>
    ⟨(R.has (hx j hj).1).2.2.1, (R.has (hx j hj).2.1).2.2.1, (R.has (hx j hj).1).1, (R.has (hx j hj).2.1).1,
      (hx j hj).2.2.1, (hx j hj).2.2.2⟩⟩
  refine ⟨rep_put (R.need _) hr k' c' ?_, F⟩
  rw [e']
  exact sumTo_congr count fun j hj => by rw [(R.has (hx j hj).1).2.1, (R.has (hx j hj).2.1).2.1]

theorem sim_shift (f d t amount count : Nat) (h : Step.Holds E (.shift f d t amount count) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.shift f d t amount count) σ).ok) :
    Rep I M' (Step.val1 E I (.shift f d t amount count) σ) ∧ (Step.val1 E I (.shift f d t amount count) σ).facts := by
  obtain ⟨-, hr, h1, h2, h3, hd0, hd1, ht⟩ := ok
  have hr' := hr
  unfold Room at hr'
  obtain ⟨cd0, vd0, od0, -⟩ := R.has hd0
  obtain ⟨cd1, vd1, od1, -⟩ := R.has hd1
  obtain ⟨c0, c1, e', k'⟩ := h ⟨h1, h2, h3, od0, od1, cd0, cd1, fun j hj =>
    ⟨(R.has (ht j hj).1).2.2.1, (R.has (ht j hj).1).1, (ht j hj).2.1, (ht j hj).2.2⟩⟩
  have tv : ∀ j, j < 3 * count → σ.val (t + 24 * j) = elt M (t + 24 * j) := fun j hj => (R.has (ht j hj).1).2.1
  have ef : shiftFold (fun j => elt M (t + 72 * j)) (fun j => elt M (t + 72 * j + 24)) (fun j => elt M (t + 72 * j + 48)) amount count
      (elt M d, elt M (d + 24)) = shiftFold (fun j => σ.val (t + 72 * j)) (fun j => σ.val (t + 72 * j + 24))
      (fun j => σ.val (t + 72 * j + 48)) amount count (σ.val d, σ.val (d + 24)) := by
    rw [vd0, vd1]
    refine shiftFold_congr amount _ count fun j hj => ⟨?_, ?_, ?_⟩
    · have := tv (3 * j) (by omega); rw [show t + 24 * (3 * j) = t + 72 * j by omega] at this; exact this.symm
    · have := tv (3 * j + 1) (by omega); rw [show t + 24 * (3 * j + 1) = t + 72 * j + 24 by omega] at this; exact this.symm
    · have := tv (3 * j + 2) (by omega); rw [show t + 24 * (3 * j + 2) = t + 72 * j + 48 by omega] at this; exact this.symm
  rw [ef] at e'
  refine ⟨rep_room R hr k' (fun x u hx => ?_) (fun x w hx => ?_) rfl rfl, F⟩
  · rcases put_elts hx with ⟨rfl, rfl⟩ | ⟨h0, hs⟩
    · exact .inr ⟨c1, congrArg Prod.snd e', room_ok24 (d := d + 24) (n := 24) ⟨by omega, by omega⟩ (by decide), by omega⟩
    · rcases put_elts h0 with ⟨rfl, rfl⟩ | ⟨h0', hs'⟩
      · exact .inr ⟨c0, congrArg Prod.fst e', od0, by omega⟩
      · exact .inl ⟨h0', by unfold SepN at hs hs'; omega⟩
  · obtain ⟨h0, hs⟩ := put_wds hx
    obtain ⟨h0', hs'⟩ := put_wds h0
    exact ⟨h0', by omega⟩

theorem sim_eqPowers (d at_ rem xb cubes : Nat) (h : Step.Holds E (.eqPowers d at_ rem xb cubes) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.eqPowers d at_ rem xb cubes) σ).ok) :
    Rep I M' (Step.val1 E I (.eqPowers d at_ rem xb cubes) σ) ∧ (Step.val1 E I (.eqPowers d at_ rem xb cubes) σ).facts := by
  obtain ⟨-, hr, hw, hwp, hrem, h1, h2, h3, hx, hc⟩ := ok
  obtain ⟨y, ey⟩ := Option.isSome_iff_exists.mp hw
  obtain ⟨gy, ga, ga8⟩ := R.wds at_ y ey
  rw [ey] at hwp
  obtain ⟨c', e', k'⟩ := h ⟨by rw [gy]; exact hwp, by simp only [heap] at ga; omega, by simp only [input] at ga8; omega, hrem,
    room_ok24 hr (by decide), h1, h2, h3, fun j hj => ⟨(R.has (hx j hj).1).2.2.1, (R.has (hx j hj).1).1, (hx j hj).2⟩,
    fun j hj => ⟨(R.has (hc j hj).1).2.2.1, (R.has (hc j hj).1).1, (hc j hj).2⟩⟩
  refine ⟨rep_put (R.need _) hr k' c' ?_, F⟩
  rw [e', gy, ey]
  refine eqPowVal_congr y _ _ (fun i hi => ⟨?_, ?_⟩) fun j m hj hm => ?_
  · have := (R.has (hx (2 * i) (by omega)).1).2.1; rw [show xb + 24 * (2 * i) = xb + 48 * i by omega] at this; exact this.symm
  · have := (R.has (hx (2 * i + 1) (by omega)).1).2.1
    rw [show xb + 24 * (2 * i + 1) = xb + 48 * i + 24 by omega] at this; exact this.symm
  · have hjm : 8 * j + m < 8 * ((E.ends - cubes) / 192) := by omega
    have := (R.has (hc (8 * j + m) hjm).1).2.1
    rw [show cubes + 24 * (8 * j + m) = cubes + 192 * j + 24 * m by omega] at this; exact this.symm

/-! ## The steps that keep the elements -/

theorem sim_same (a b : Nat) (h : Step.Holds E (.same a b) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.same a b) σ).ok) :
    Rep I M' (Step.val1 E I (.same a b) σ) ∧ (Step.val1 E I (.same a b) σ).facts := by
  obtain ⟨-, ha, hb⟩ := ok
  obtain ⟨-, va, oa, -⟩ := R.has ha
  obtain ⟨-, vb, ob, -⟩ := R.has hb
  obtain ⟨rfl, hbytes⟩ := h ⟨oa, ob⟩
  refine ⟨(R.need _).fact _, F, ?_⟩
  rw [va, vb]
  apply elt_bytes
  intro k hk
  have := congrArg (fun l => l.getD k 0) hbytes
  simp only [bytesAt_getD _ _ _ _ hk] at this
  exact this

theorem sim_canon (a count : Nat) (h : Step.Holds E (.canon a count) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.canon a count) σ).ok) :
    Rep I M' (Step.val1 E I (.canon a count) σ) ∧ (Step.val1 E I (.canon a count) σ).facts := by
  obtain ⟨-, ha, h1, h2, h3⟩ := ok
  obtain ⟨rfl, hc⟩ := h ⟨h1, h2, by simp only [input] at ha; omega, h3⟩
  refine ⟨rep_frame R (out := fun _ => False) (fun _ _ _ => rfl) (fun _ f => f.elim) (fun x v hx => ?_)
    (fun x w hx => .inl ⟨hx, fun _ _ f => f⟩) R.dig R.pool, F⟩
  have hx : (if a ≤ x ∧ x < a + 24 * count ∧ (x - a) % 24 = 0 then some (elt I x) else σ.elts x) = some v := hx
  split at hx
  · rename_i hm
    cases hx
    obtain ⟨m1, m2, m3⟩ := hm
    have ex : x = a + 24 * ((x - a) / 24) := by omega
    have c := hc ((x - a) / 24) (by omega)
    rw [← ex] at c
    refine .inr ⟨c, elt_bytes fun k hk => fixed_input R (by omega) (by omega), ⟨by simp only [input] at ha; omega, by omega⟩,
      by simp only [heap, input] at ha ⊢; omega⟩
  · exact .inl ⟨hx, fun _ _ f => f⟩

theorem sim_grind (g : Nat) (h : Step.Holds E (.grind g) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.grind g) σ).ok) :
    Rep I M' (Step.val1 E I (.grind g) σ) ∧ (Step.val1 E I (.grind g) σ).facts := by
  obtain ⟨-, hg⟩ := ok
  obtain ⟨rfl, hz⟩ := h hg
  exact ⟨(R.need _).fact _, F, by rw [state_word R]; exact hz⟩

theorem sim_poolEnd (h : Step.Holds E .poolEnd M M') (R : Rep I M σ) (F : σ.facts) :
    Rep I M' (Step.val1 E I .poolEnd σ) ∧ (Step.val1 E I .poolEnd σ).facts := by
  obtain ⟨e0, hp⟩ := h trivial
  refine ⟨by rw [e0]; exact R.fact _, F, ?_⟩
  have e : adr σ.pool = get64 M (adr pool) := by rw [← R.pool]; exact UInt64.ofNat_toNat
  have e8 : adr accountData - 8 = adr (input + 88) := by decide
  rw [e, hp, e8, get64_bytes (fun k hk => fixed_input R (by omega) (by simp only [input]; omega))]

/-! ## The steps that write the transcript or the pool -/

theorem not_hs {x w k : Nat} (hx : heap + 128 ≤ x) (hw : x + w ≤ 2 ^ 64) (hk : k < w) :
    ¬ (Within heap 32 (adr x + UInt64.ofNat k) ∨ Within slices 32 (adr x + UInt64.ofNat k)) := by
  rintro (h | h)
  · exact heap_apart hx hw (by omega) hk h
  · exact heap_apart hx hw (by simp only [slices]; omega) hk h

theorem hs_heap {z : UInt64} (h : Within heap 32 z ∨ Within slices 32 z) : heap ≤ z.toNat ∧ z.toNat < input := by
  rcases h with h | h
  · exact within_heap (by omega) (by lits) h
  · exact within_heap (by simp only [slices]; omega) (by lits) h

theorem pool_not_hs {k : Nat} (hk : k < 8) :
    ¬ (Within heap 32 (adr pool + UInt64.ofNat k) ∨ Within slices 32 (adr pool + UInt64.ofNat k)) := by
  rintro (h | h)
  · exact not_within (by lits) (by lits) (.inr (by lits)) hk h
  · exact not_within (by lits) (by lits) (.inr (by lits)) hk h

/-- A step that writes only the transcript and its slices. -/
theorem rep_hs {I M M' : Bytes} {σ : VSt} (R : Rep I M σ) (hk : Keeps M M' fun z => Within heap 32 z ∨ Within slices 32 z)
    (d : List UInt8) (hd : digestAt M' = d) : Rep I M' { σ with dig := d } :=
  rep_frame R hk (fun z h => hs_heap h)
    (fun x v hx => .inl ⟨hx, fun k hk' => not_hs (R.elts x v hx).2.2.2 (R.elts x v hx).2.2.1.2 hk'⟩)
    (fun x w hx => .inl ⟨hx, fun k hk' => not_hs (R.wds x w hx).2.1 (by have := (R.wds x w hx).2.2; simp only [input] at this; omega) hk'⟩)
    hd (by rw [pool_keep hk fun k hk' => pool_not_hs hk']; exact R.pool)

theorem sim_take (a len : Nat) (h : Step.Holds E (.take a len) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.take a len) σ).ok) :
    Rep I M' (Step.val1 E I (.take a len) σ) ∧ (Step.val1 E I (.take a len) σ).facts := by
  obtain ⟨-, ha, h1, h2⟩ := ok
  obtain ⟨hd, k'⟩ := h ⟨by simp only [input] at ha; omega, h1, h2, .inr (by simp only [slices, heap, input] at ha ⊢; omega)⟩
  refine ⟨rep_hs (R.need _) k' _ ?_, F⟩
  rw [hd, R.dig, bytesAt_congr fun j hj => fixed_input R ha (by omega)]

theorem sim_next (h : Step.Holds E .next M M') (R : Rep I M σ) (F : σ.facts) :
    Rep I M' (Step.val1 E I .next σ) ∧ (Step.val1 E I .next σ).facts := by
  obtain ⟨hd, k'⟩ := h trivial
  exact ⟨rep_hs R k' _ (by rw [hd, R.dig]), F⟩

theorem sim_setPool (v : Nat) (h : Step.Holds E (.setPool v) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.setPool v) σ).ok) :
    Rep I M' (Step.val1 E I (.setPool v) σ) ∧ (Step.val1 E I (.setPool v) σ).facts := by
  obtain ⟨-, hv⟩ := ok
  obtain ⟨hp, k'⟩ := h hv
  have hpool : pool + 8 ≤ input := by lits
  refine ⟨rep_frame R k' (fun z hz => within_heap (by simp only [pool]; omega) hpool hz)
    (fun x u hx => .inl ⟨hx, fun k hk' => heap_apart (R.elts x u hx).2.2.2 (R.elts x u hx).2.2.1.2 (by simp only [pool]; omega) hk'⟩)
    (fun x w hx => .inl ⟨hx, fun k hk' => heap_apart (R.wds x w hx).2.1
      (by have := (R.wds x w hx).2.2; simp only [input] at this; omega) (by simp only [pool]; omega) hk'⟩)
    (by rw [dig_keep k' fun k hk' => not_within (by lits) (by simp only [heap]; omega)
      (.inl (by lits)) hk']; exact R.dig)
    (by rw [hp]; exact toNat_adr hv), F⟩

theorem sim_name (ws : List UInt64) (h : Step.Holds E (.name ws) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.name ws) σ).ok) :
    Rep I M' (Step.val1 E I (.name ws) σ) ∧ (Step.val1 E I (.name ws) σ).facts := by
  obtain ⟨-, hl⟩ := ok
  obtain ⟨hw, k'⟩ := h (by show ws.length ≤ 4; omega)
  rw [hl] at k'
  have hst : state + 8 * 4 ≤ input := by lits
  refine ⟨rep_frame R k' (fun z hz => within_heap (by simp only [state]; omega) hst hz)
    (fun x u hx => .inl ⟨hx, fun k hk' => heap_apart (R.elts x u hx).2.2.2 (R.elts x u hx).2.2.1.2 (by simp only [state]; omega) hk'⟩)
    (fun x w hx => .inl ⟨hx, fun k hk' => heap_apart (R.wds x w hx).2.1
      (by have := (R.wds x w hx).2.2; simp only [input] at this; omega) (by simp only [state]; omega) hk'⟩)
    (digest_of_words ws hl hw)
    (by rw [pool_keep k' fun k hk' => not_within (by lits) (by lits)
      (.inr (by lits)) hk']; exact R.pool), F⟩

end Steps

/-! ## The queries: what they read is what the values say -/

section Queries
variable {I M : Bytes} {σ : VSt}
open Dsig.LastProof.Multiproof

theorem view_fixed (R : Rep I M σ) {z : UInt64} (hz : z.toNat < 0x200000000 ∨ input ≤ z.toNat) : viewMem I σ z = M z := by
  unfold viewMem
  have := z.toNat_lt
  have h1 : ¬ (z - adr heap).toNat < 32 := by
    intro hh; rw [sub_toNat, toNat_adr (by lits)] at hh; split at hh <;> lits
  have h2 : ¬ (z - adr pool).toNat < 8 := by
    intro hh; rw [sub_toNat, toNat_adr (by lits)] at hh; split at hh <;> lits
  rw [if_neg h1, if_neg h2]
  exact (R.fixed z hz).symm

theorem view_nat (R : Rep I M σ) {z : Nat} (hz : z < 0x200000000 ∨ input ≤ z ∧ z < 2 ^ 64) : viewMem I σ (adr z) = M (adr z) := by
  apply view_fixed R
  rcases hz with h | h
  · left; rw [toNat_adr (by omega)]; exact h
  · right; rw [toNat_adr h.2]; exact h.1

theorem view_dig (R : Rep I M σ) : digestAt (viewMem I σ) = digestAt M := by
  unfold digestAt
  apply bytesAt_congr
  intro j hj
  have e : (0x300000000 : UInt64) + UInt64.ofNat j - adr heap = UInt64.ofNat j := by
    rw [heap_lit, UInt64.add_comm, UInt64.add_sub_cancel]
  unfold viewMem
  rw [e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), if_pos hj, ← R.dig]
  exact bytesAt_getD _ _ _ _ hj

theorem view_pool (R : Rep I M σ) : get64 (viewMem I σ) (adr pool) = get64 M (adr pool) := by
  have e : get64 (viewMem I σ) (adr pool) = get64 (put64 M (adr pool) (adr σ.pool)) (adr pool) := by
    apply get64_congr
    intro i hi
    have hi' : i.toNat < 8 := by have := UInt64.lt_iff_toNat_lt.mp hi; simpa using this
    have e0 : adr pool + i - adr heap = 96 + i := by
      rw [show adr pool = 96 + adr heap by decide, UInt64.add_assoc, UInt64.add_comm (adr heap) i, ← UInt64.add_assoc,
        UInt64.add_sub_cancel]
    have e1 : (adr pool + i - adr heap).toNat = 96 + i.toNat := by
      rw [e0, UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have e2 : adr pool + i - adr pool = i := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
    unfold viewMem put64
    rw [e1, e2, if_neg (by omega), if_pos hi', if_pos hi]
  rw [e, get64_put64, ← R.pool]; exact UInt64.ofNat_toNat

theorem view_bytes (R : Rep I M σ) {a n : Nat} (h : a + n ≤ 0x200000000 ∨ input ≤ a ∧ a + n ≤ 2 ^ 64) :
    bytesAt (viewMem I σ) (adr a) n = bytesAt M (adr a) n := by
  apply bytesAt_congr
  intro j hj
  rw [adr_add]
  exact view_nat R (by omega)

theorem view_chunks (R : Rep I M σ) {a n : Nat} (h : a + 32 * n ≤ 0x200000000 ∨ input ≤ a ∧ a + 32 * n ≤ 2 ^ 64) :
    chunks (viewMem I σ) a n = chunks M a n := by
  unfold chunks
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  exact view_bytes R (by omega)

theorem view_elt (R : Rep I M σ) {a : Nat} (ha : input ≤ a) (h24 : a + 24 ≤ 2 ^ 64) : elt (viewMem I σ) a = elt M a :=
  elt_bytes fun k hk => by rw [adr_add]; exact view_nat R (.inr ⟨by omega, by omega⟩)

theorem view_rootPowN (R : Rep I M σ) {D : Nat} (hD : D ≤ 27) (x : Nat) : rootPowN (viewMem I σ) D x = rootPowN M D x := by
  unfold rootPowN
  refine foldl_congr2 _ rfl fun acc j hj => ?_
  rw [get64_bytes (M := viewMem I σ) (M' := M) fun k hk => by rw [adr_add]; exact view_nat R (.inl (by omega))]

theorem view_numOf (R : Rep I M σ) {at_ q : Nat} (ha : input ≤ at_) (hq : at_ + q < 2 ^ 64) :
    numOf at_ (viewMem I σ) q = numOf at_ M q := by
  unfold numOf; rw [view_nat R (.inr ⟨by omega, hq⟩)]

theorem view_placeOf (R : Rep I M σ) (p : Plan) (i : Nat) : placeOf p i (viewMem I σ) = placeOf p i M := by
  funext q; unfold placeOf; rw [view_dig R]

theorem view_keyOf (R : Rep I M σ) (p : Plan) (i : Nat) {at_ q : Nat} (ha : input ≤ at_) (hq : at_ + q < 2 ^ 64) :
    keyOf p i at_ (viewMem I σ) q = keyOf p i at_ M q := by
  unfold keyOf; rw [view_numOf R ha hq, view_placeOf R]

theorem rowBytes_le (p : Plan) (i : Nat) (hk : (p.rounds[i]!).k ≤ 26) : p.rowBytes i ≤ 24 * 2 ^ 26 := by
  unfold Plan.rowBytes Plan.symbol Plan.fe
  rw [Nat.shiftLeft_eq]
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  generalize 2 ^ (p.rounds[i]!).k = K at *
  split <;> omega

theorem pathBytes_le (p : Plan) (i : Nat) (hD : (p.rounds[i]!).D ≤ 27) : p.pathBytes i ≤ 32 * 54 := by
  unfold Plan.pathBytes Plan.own Plan.ownFixed
  split
  · rename_i h0; subst h0; omega
  · omega

/-- The rows of a round lie within `2^40` bytes of their start. -/
theorem rows_fit (p : Plan) (i at_ q : Nat) (ht : (p.rounds[i]!).t < 255) (hk : (p.rounds[i]!).k ≤ 26) (hD : (p.rounds[i]!).D ≤ 27)
    (hq : q < (p.rounds[i]!).t) : rowAt p i at_ q + p.rowBytes i + p.pathBytes i ≤ at_ + 2 ^ 40 := by
  have h1 := rowBytes_le p i hk
  have h2 := pathBytes_le p i hD
  have h3 : q * (p.rowBytes i + p.pathBytes i) ≤ 253 * (24 * 2 ^ 26 + 32 * 54) := Nat.mul_le_mul (by omega) (by omega)
  unfold rowAt
  generalize q * (p.rowBytes i + p.pathBytes i) = X at *
  omega

theorem rowAt_ge (p : Plan) (i at_ q : Nat) : at_ ≤ rowAt p i at_ q := by
  unfold rowAt; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem view_rowBytes (R : Rep I M σ) {p : Plan} {i at_ q : Nat} (ha : input ≤ at_) (ha2 : at_ + 2 ^ 40 ≤ 2 ^ 63)
    (hfit : rowAt p i at_ q + p.rowBytes i + p.pathBytes i ≤ at_ + 2 ^ 40) :
    rowBytesOf p i at_ (viewMem I σ) q = rowBytesOf p i at_ M q :=
  view_bytes R (.inr ⟨Nat.le_trans ha (rowAt_ge p i at_ q), by omega⟩)

theorem view_symOf (R : Rep I M σ) {p : Plan} {i at_ q : Nat} (ha : input ≤ at_) (ha2 : at_ + 2 ^ 40 ≤ 2 ^ 63)
    (hfit : rowAt p i at_ q + p.rowBytes i + p.pathBytes i ≤ at_ + 2 ^ 40) {b : Nat} (hb : b < 2 ^ (p.rounds[i]!).k) :
    symOf p i at_ (viewMem I σ) q b = symOf p i at_ M q b := by
  unfold symOf
  split
  · rw [view_rowBytes R ha ha2 hfit]
  · rename_i hi
    have hrb : p.rowBytes i = 24 * 2 ^ (p.rounds[i]!).k := by
      unfold Plan.rowBytes Plan.symbol Plan.fe; rw [if_neg hi, Nat.shiftLeft_eq]
    have hb' : 24 * b + 24 ≤ p.rowBytes i := by rw [hrb]; generalize 2 ^ (p.rounds[i]!).k = K at hb ⊢; omega
    have := rowAt_ge p i at_ q
    exact view_elt R (by omega) (by omega)

theorem view_rowsOf (R : Rep I M σ) {p : Plan} {i at_ : Nat} (ha : input ≤ at_) (ha2 : at_ + 2 ^ 40 ≤ 2 ^ 63)
    (hfit : ∀ q, q < (p.rounds[i]!).t → rowAt p i at_ q + p.rowBytes i + p.pathBytes i ≤ at_ + 2 ^ 40)
    (hnum : ∀ q, q < (p.rounds[i]!).t → numOf at_ (viewMem I σ) q = numOf at_ M q) (fixed two : Bool) (hf : fixed = true → i = 0) :
    rowsOf p i at_ (viewMem I σ) fixed two = rowsOf p i at_ M fixed two := by
  unfold rowsOf
  apply List.map_congr_left
  intro q hq
  have hq := List.mem_range.mp hq
  have hr := view_rowBytes R ha ha2 (hfit q hq)
  have hr0 := rowAt_ge p i at_ q
  have hfq := hfit q hq
  unfold leafOf
  rw [hnum q hq, view_placeOf R, hr]
  by_cases hfx : fixed = true
  · rw [if_pos hfx, if_pos hfx]
    have : p.pathBytes i = 32 * Plan.own (p.rounds[i]!) + 32 * p.ownFixed := by
      unfold Plan.pathBytes; rw [if_pos (hf hfx)]; omega
    rw [view_chunks R (.inr ⟨by omega, by omega⟩)]
  · rw [if_neg hfx, if_neg hfx]
    have : 32 * Plan.own (p.rounds[i]!) ≤ p.pathBytes i := by unfold Plan.pathBytes; omega
    rw [view_chunks R (.inr ⟨by omega, by omega⟩)]

theorem chunks_add (M : Bytes) (a n k : Nat) : chunks M a (n + k) = chunks M a n ++ chunks M (a + 32 * n) k := by
  unfold chunks
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  rw [show a + 32 * (n + j) = a + 32 * n + 32 * j by omega]

/-- Two counts of siblings with which an opening is accepted, reading them all, are one. -/
theorem opened_unique {cap : List (List UInt8)} {b m : Nat} {drawn : List Nat} {rows : List (Row (List UInt8))} (V : Bytes) (a : Nat)
    {u u' : Nat} (h : opened node2 cap b m drawn rows (chunks V a u) = some [])
    (h' : opened node2 cap b m drawn rows (chunks V a u') = some []) : u = u' := by
  have key : ∀ u u', u ≤ u' → opened node2 cap b m drawn rows (chunks V a u) = some [] →
      opened node2 cap b m drawn rows (chunks V a u') = some [] → u = u' := by
    intro u u' hle h h'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [chunks_add, opened_append node2 _ h] at h'
    simp only [List.nil_append, Option.some.injEq] at h'
    have := congrArg List.length h'
    simp [chunks] at this
    omega
  rcases Nat.le_total u u' with hl | hl
  · exact key u u' hl h h'
  · exact (key u' u hl h' h).symm

theorem merkle_unique {p : Plan} {i cap at_ : Nat} {second : Option Second} {V : Bytes} {u u' : Nat × Nat}
    (h : MerkleAt p i cap at_ second V u) (h' : MerkleAt p i cap at_ second V u') : u = u' := by
  rcases u with ⟨a, b⟩
  rcases u' with ⟨a', b'⟩
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have e1 : a = a' := opened_unique V _ h1 h1'
  subst e1
  cases second with
  | none =>
    have e2 : b = 0 := h2
    have e2' : b' = 0 := h2'
    rw [e2, e2']
  | some f =>
    have e2 := opened_unique V _ h2 h2'
    simp only at e2
    rw [e2]

theorem opened_rows {cap : List (List UInt8)} {b m : Nat} {drawn : List Nat} {rows : List (Row (List UInt8))} {aux : List (List UInt8)}
    (h : opened node2 cap b m drawn rows aux = some []) : aux.length ≤ m * rows.length := by
  have := opened_len node2 h; simpa using this

namespace Query

/-- The plan, addresses and actual memory at entry to a query function. -/
structure RoundData where
  plan : Plan
  idx : Nat
  cap : Nat
  start : Nat
  final : Nat
  w : Places
  snd : Option Second
  initial : Bytes

abbrev RoundData.pre (q : RoundData) := QueriesPre q.plan q.idx q.cap q.start q.final q.w q.snd q.initial

/-- Transfer the known-read obligations to the actual memory. The frame
relation supplies the canonical coefficient bytes, the lower bounds that
exclude the SHA scratch area, the pool cursor and each read-only root word. -/
theorem RoundData.pre_of_known {E : Env} {I M : Bytes} {σ : VSt}
    (f i cap at_ final : Nat) (w : Places) (second : Option Second) (R : Rep I M σ)
    (ok : (Step.val1 E I (.queries f i cap at_ final w second) σ).ok) :
    (RoundData.mk E.p i cap at_ final w second M).pre := by
  change QueriesPre E.p i cap at_ final w second M
  have nd : QueriesNeed E.p i cap at_ final w second I σ := ok.2
  generalize E.p = p at nd ⊢
  obtain ⟨ht1, ht, hD1, hD, hap, hmine, htab, hfin, hat, hcap, hpool, hat2, hcap2, hpool2, hroots, hsec, shape⟩ := nd
  exact ⟨ht1, ht, hD1, hD, hap, hmine,
    fun b hb => ⟨(R.has (htab b hb).1).2.2.1, (R.has (htab b hb).1).2.2.2, (R.has (htab b hb).1).1, (htab b hb).2⟩,
    fun hl j hj => ⟨(R.has (hfin hl j hj).1).2.2.1, (R.has (hfin hl j hj).1).2.2.2, (R.has (hfin hl j hj).1).1, (hfin hl j hj).2⟩,
    hat, hcap, by rw [R.pool]; exact hpool, hat2, hcap2, by rw [R.pool]; exact hpool2,
    fun j hj => by
      rw [get64_bytes fun k hk => R.fixed _ (.inl (by rw [adr_toNat_add (by omega)]; omega))]; exact hroots j hj, hsec, shape⟩

end Query

#assert_std_axioms SolanaLift.LastProof.Query.RoundData.pre_of_known

theorem sim_queries {E : Env} {I M M' : Bytes} {σ : VSt} (f i cap at_ final : Nat) (w : Places) (second : Option Second)
    (h : Step.Holds E (.queries f i cap at_ final w second) M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I (.queries f i cap at_ final w second) σ).ok) :
    Rep I M' (Step.val1 E I (.queries f i cap at_ final w second) σ) ∧
      (Step.val1 E I (.queries f i cap at_ final w second) σ).facts := by
  show Rep I M' (queriesVal E.p i cap at_ final w second I σ) ∧ (queriesVal E.p i cap at_ final w second I σ).facts
  have nd : QueriesNeed E.p i cap at_ final w second I σ := ok.2
  have h' : QueriesPre E.p i cap at_ final w second M → QueriesPost E.p i cap at_ final w second M M' := h
  have pre : QueriesPre E.p i cap at_ final w second M :=
    Query.RoundData.pre_of_known (E := E) f i cap at_ final w second R ok
  generalize E.p = p at h' nd pre ⊢
  obtain ⟨ht1, ht, hD1, hD, hap, hmine, htab, hfin, hat, hcap, hpool, hat2, hcap2, hpool2, hroots, hsec, shape⟩ := nd
  have hk26 := shape.width
  have hcm := shape.depth
  have hsecI := shape.fixed
  obtain ⟨hnum, hkey, hdig, hmerk, hval, hkeep⟩ := h' pre
  have hfit : ∀ q, q < (p.rounds[i]!).t → rowAt p i at_ q + p.rowBytes i + p.pathBytes i ≤ at_ + 2 ^ 40 :=
    fun q hq => rows_fit p i at_ q ht hk26 hD hq
  have eNum : ∀ q, q < (p.rounds[i]!).t → numOf at_ (viewMem I σ) q = numOf at_ M q := fun q hq => view_numOf R hat (by omega)
  have eSym : ∀ q, q < (p.rounds[i]!).t → ∀ b, b < 2 ^ (p.rounds[i]!).k → symOf p i at_ (viewMem I σ) q b = symOf p i at_ M q b :=
    fun q hq b hb => view_symOf R hat hat2 (hfit q hq) hb
  have eRowsF : ∀ two, rowsOf p i at_ (viewMem I σ) false two = rowsOf p i at_ M false two :=
    fun two => view_rowsOf R hat hat2 hfit eNum false two (fun e => by cases e)
  have hcap27 : 32 * 2 ^ (p.rounds[i]!).cap ≤ 2 ^ 32 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show (p.rounds[i]!).cap ≤ 27 by omega)
    generalize 2 ^ (p.rounds[i]!).cap = K at *
    omega
  have eCap : chunks (viewMem I σ) cap (2 ^ (p.rounds[i]!).cap) = chunks M cap (2 ^ (p.rounds[i]!).cap) :=
    view_chunks R (.inr ⟨hcap, by omega⟩)
  have eP : (get64 (viewMem I σ) (adr pool)).toNat = σ.pool := by rw [view_pool R, R.pool]
  have ePl := view_placeOf R p i
  have hm : ∃ u, MerkleAt p i cap at_ second (viewMem I σ) u ∧ (get64 M' (adr pool)).toNat = σ.pool + 32 * (u.1 + u.2) := by
    obtain ⟨used, ho1, hrest⟩ := hmerk
    have hu : used ≤ (p.rounds[i]!).m * (p.rounds[i]!).t := by
      have := opened_rows ho1
      simp only [chunks, rowsOf, List.length_map, List.length_range] at this
      exact this
    have hmt : (p.rounds[i]!).m * (p.rounds[i]!).t ≤ 27 * 254 := Nat.mul_le_mul (by omega) (by omega)
    have hu' : 32 * used ≤ 32 * (27 * 254) := by omega
    rw [R.pool] at ho1 hrest
    have eC1 := view_chunks R (a := σ.pool) (n := used) (.inr ⟨hpool, by omega⟩)
    cases second with
    | none =>
      refine ⟨(used, 0), ⟨?_, rfl⟩, by rw [hrest]; rfl⟩
      rw [eP, eCap, ePl, eRowsF]
      rw [eC1]
      exact ho1
    | some fs =>
      obtain ⟨used', ho2, hp2⟩ := hrest
      obtain ⟨hi0, hfm⟩ := hsecI fs rfl
      have hu2 : used' ≤ p.fixed.m * (p.rounds[i]!).t := by
        have := opened_rows ho2
        simp only [chunks, rowsOf, List.length_map, List.length_range] at this
        exact this
      have hmt2 : p.fixed.m * (p.rounds[i]!).t ≤ 27 * 254 := Nat.mul_le_mul (by omega) (by omega)
      have hu2' : 32 * used' ≤ 32 * (27 * 254) := by omega
      have hsc : fs.cap + 32 * 2 ^ p.fixed.cap ≤ 0x200000000 := hsec
      refine ⟨(used, used'), ⟨?_, ?_⟩, hp2⟩
      · rw [eP, eCap, ePl, eRowsF, eC1]
        exact ho1
      · show opened node2 (chunks (viewMem I σ) fs.cap (2 ^ p.fixed.cap)) p.ownFixed p.fixed.m
          ((List.range (p.rounds[i]!).t).map (placeOf p i (viewMem I σ))) (rowsOf p i at_ (viewMem I σ) true true)
          (chunks (viewMem I σ) ((get64 (viewMem I σ) (adr pool)).toNat + 32 * used) used') = some []
        rw [eP, ePl, view_rowsOf R hat hat2 hfit eNum true true (fun _ => hi0), view_chunks R (.inl hsc),
          view_chunks R (a := σ.pool + 32 * used) (n := used') (.inr ⟨by omega, by omega⟩)]
        exact ho2
  obtain ⟨u, hmu, hpu⟩ := hm
  have eu : usedOf p i cap at_ second (viewMem I σ) = u := by
    unfold usedOf
    rw [dif_pos ⟨u, hmu⟩]
    exact merkle_unique (Classical.choose_spec (⟨u, hmu⟩ : ∃ u, MerkleAt p i cap at_ second (viewMem I σ) u)) hmu
  have eVal : ∀ q, q < (p.rounds[i]!).t → elt M' (w.values + 24 * q) =
      sumTo (fun b => CommRingOps.mul (symOf p i at_ (viewMem I σ) q b) (σ.val (w.table + 24 * b))) (2 ^ (p.rounds[i]!).k) := by
    intro q hq
    rw [(hval q hq).2.1]
    exact sumTo_congr _ fun b hb => by rw [eSym q hq b hb, (R.has (htab b hb).1).2.1]
  have bV : heap + 128 ≤ w.values ∧ w.values + 24 * (p.rounds[i]!).t ≤ input := hmine (w.values, 24 * (p.rounds[i]!).t) (by simp)
  have bP : heap + 128 ≤ w.points ∧ w.points + 8 * (p.rounds[i]!).t ≤ input := hmine (w.points, 8 * (p.rounds[i]!).t) (by simp)
  have bD : heap + 128 ≤ w.drawn ∧ w.drawn + 8 * (p.rounds[i]!).t ≤ input := hmine (w.drawn, 8 * (p.rounds[i]!).t) (by simp)
  have bN : heap + 128 ≤ w.nodes ∧ w.nodes + 40 * ((p.rounds[i]!).t + 1) ≤ input :=
    hmine (w.nodes, 40 * ((p.rounds[i]!).t + 1)) (by simp)
  have bF : ∀ fs, second = some fs → heap + 128 ≤ fs.nodes ∧ fs.nodes + 40 * ((p.rounds[i]!).t + 1) ≤ input :=
    fun fs e => hmine (fs.nodes, 40 * ((p.rounds[i]!).t + 1)) (by subst e; simp)
  -- every byte the queries write lies in the heap, and none of what is known elsewhere
  have hout : ∀ z, (Within heap 32 z ∨ Within slices 32 z ∨ Within pool 8 z ∨ Within w.values (24 * (p.rounds[i]!).t) z ∨
      Within w.points (8 * (p.rounds[i]!).t) z ∨ Within w.drawn (8 * (p.rounds[i]!).t) z ∨
      Within w.nodes (40 * ((p.rounds[i]!).t + 1)) z ∨ ∃ fs, second = some fs ∧ Within fs.nodes (40 * ((p.rounds[i]!).t + 1)) z) →
      heap ≤ z.toNat ∧ z.toNat < input := by
    rintro z (hz | hz | hz | hz | hz | hz | hz | ⟨fs, e, hz⟩)
    · exact within_heap (by omega) (by lits) hz
    · exact within_heap (by lits) (by lits) hz
    · exact within_heap (by lits) (by lits) hz
    · exact within_heap (by omega) bV.2 hz
    · exact within_heap (by omega) bP.2 hz
    · exact within_heap (by omega) bD.2 hz
    · exact within_heap (by omega) bN.2 hz
    · exact within_heap (by have := bF fs e; omega) (bF fs e).2 hz
  have apart : ∀ x wd, heap + 128 ≤ x → x + wd ≤ 2 ^ 64 →
      (x + wd ≤ w.values ∨ w.values + 24 * (p.rounds[i]!).t ≤ x) → (x + wd ≤ w.points ∨ w.points + 8 * (p.rounds[i]!).t ≤ x) →
      (x + wd ≤ w.drawn ∨ w.drawn + 8 * (p.rounds[i]!).t ≤ x) → (x + wd ≤ w.nodes ∨ w.nodes + 40 * ((p.rounds[i]!).t + 1) ≤ x) →
      (∀ fs, second = some fs → x + wd ≤ fs.nodes ∨ fs.nodes + 40 * ((p.rounds[i]!).t + 1) ≤ x) →
      ∀ k, k < wd → ¬ (Within heap 32 (adr x + UInt64.ofNat k) ∨ Within slices 32 (adr x + UInt64.ofNat k) ∨
        Within pool 8 (adr x + UInt64.ofNat k) ∨ Within w.values (24 * (p.rounds[i]!).t) (adr x + UInt64.ofNat k) ∨
        Within w.points (8 * (p.rounds[i]!).t) (adr x + UInt64.ofNat k) ∨ Within w.drawn (8 * (p.rounds[i]!).t) (adr x + UInt64.ofNat k) ∨
        Within w.nodes (40 * ((p.rounds[i]!).t + 1)) (adr x + UInt64.ofNat k) ∨
        ∃ fs, second = some fs ∧ Within fs.nodes (40 * ((p.rounds[i]!).t + 1)) (adr x + UInt64.ofNat k)) := by
    intro x wd hx hx64 sV sP sD sN sF k hk
    rintro (hz | hz | hz | hz | hz | hz | hz | ⟨fs, rfl, hz⟩)
    · exact heap_apart hx hx64 (by lits) hk hz
    · exact heap_apart hx hx64 (by lits) hk hz
    · exact heap_apart hx hx64 (by lits) hk hz
    · exact not_within (by lits) hx64 sV hk hz
    · exact not_within (by lits) hx64 sP hk hz
    · exact not_within (by lits) hx64 sD hk hz
    · exact not_within (by lits) hx64 sN hk hz
    · have := bF fs rfl
      exact not_within (by lits) hx64 (sF fs rfl) hk hz
  refine ⟨rep_frame R hkeep hout (fun x v hx => ?_) (fun x w0 hx => ?_) ?_ ?_, ?_⟩
  · have hx : (queriesVal p i cap at_ final w second I σ).elts x = some v := hx
    simp only [queriesVal] at hx
    obtain ⟨h1, s1⟩ := putWords_elts hx
    rcases putMany_elts h1 with ⟨q, hq, rfl, rfl⟩ | ⟨h2, s2⟩
    · exact .inr ⟨(hval q hq).1, eVal q hq, ⟨by lits, by lits⟩, by omega⟩
    · obtain ⟨h3, s3⟩ := clear_elts h2
      obtain ⟨h4, s4⟩ := clear_elts h3
      obtain ⟨h5, s5⟩ := clear_elts h4
      have o := (R.elts x v h5).2.2
      exact .inl ⟨h5, apart x 24 o.2 o.1.2 s2 s1 s5 s4 fun fs e => by subst e; exact s3⟩
  · have hx : (queriesVal p i cap at_ final w second I σ).wds x = some w0 := hx
    simp only [queriesVal] at hx
    rcases putWords_wds hx with ⟨q, hq, rfl, rfl⟩ | ⟨h1, s1⟩
    · refine .inr ⟨?_, by omega, by omega⟩
      rw [(hval q hq).2.2.2.2.1]
      show _ = rootPowN (viewMem I σ) (p.rounds[i]!).D (placeOf p i (viewMem I σ) (numOf at_ (viewMem I σ) q))
      rw [view_rootPowN R hD, ePl, eNum q hq]
    · obtain ⟨h2, s2⟩ := putMany_wds h1
      obtain ⟨h3, s3⟩ := clear_wds h2
      obtain ⟨h4, s4⟩ := clear_wds h3
      obtain ⟨h5, s5⟩ := clear_wds h4
      have o := (R.wds x w0 h5).2
      exact .inl ⟨h5, apart x 8 o.1 (by lits) s2 s1 s5 s4 fun fs e => by subst e; exact s3⟩
  · show digestAt M' = shaN (((p.rounds[i]!).t + 7) / 8) σ.dig
    rw [hdig, R.dig]
  · show (get64 M' (adr pool)).toNat = σ.pool + 32 * ((usedOf p i cap at_ second (viewMem I σ)).1 + (usedOf p i cap at_ second (viewMem I σ)).2)
    rw [eu]; exact hpu
  · refine ⟨F, fun q hq => by rw [eNum q hq]; exact hnum q hq, fun q hq => ?_, by rw [eu]; exact hmu,
      fun hi0 q hq b hb => by rw [view_rowBytes R hat hat2 (hfit q hq)]; exact (hval q hq).2.2.1 hi0 b hb, fun hl q hq => ?_⟩
    · rw [view_keyOf R p i hat (by omega), view_keyOf R p i hat (by omega)]; exact hkey q hq
    · dsimp only
      rw [← eVal q hq, (hval q hq).2.2.2.2.2 hl]
      exact sumTo_congr _ fun j hj => by rw [(R.has (hfin hl j hj).1).2.1, view_rootPowN R hD, ePl, eNum q hq]

end Queries

/-! ## The steps one after another -/

theorem sim_step (E : Env) (I : Bytes) (st : Step) (M M' : Bytes) (σ : VSt) (h : Step.Holds E st M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val1 E I st σ).ok) : Rep I M' (Step.val1 E I st σ) ∧ (Step.val1 E I st σ).facts := by
  cases st with
  | op o d a b => exact sim_op o d a b h R F ok
  | round f deg claim cs z => exact sim_round f deg claim cs z h R F ok
  | word d a powers => exact sim_word d a powers h R F ok
  | number d v => exact sim_number d v h R F ok
  | copy d a => exact sim_copy d a h R F ok
  | same a b => exact sim_same a b h R F ok
  | take a len => exact sim_take a len h R F ok
  | canon a count => exact sim_canon a count h R F ok
  | challenge d => exact sim_challenge d h R F ok
  | next => exact sim_next h R F
  | eqTable t x count => exact sim_eqTable t x count h R F ok
  | monomials t x count => exact sim_monomials t x count h R F ok
  | dot d a b count => exact sim_dot d a b count h R F ok
  | shift f d t amount count => exact sim_shift f d t amount count h R F ok
  | eqPowers d at_ rem xb cubes => exact sim_eqPowers d at_ rem xb cubes h R F ok
  | setPool v => exact sim_setPool v h R F ok
  | name ws => exact sim_name ws h R F ok
  | grind g => exact sim_grind g h R F ok
  | queries f i cap at_ final w second => exact sim_queries f i cap at_ final w second h R F ok
  | part f body => exact ok.2.elim
  | poolEnd => exact sim_poolEnd h R F
  | mark =>
    have e : M' = M := h trivial
    rw [e]
    exact ⟨R, F⟩

theorem runV_ok (E : Env) (I : Bytes) : ∀ (l : List Step) (σ : VSt), (runV E I l σ).ok → σ.ok
  | [], _, h => h
  | st :: l, σ, h => val_ok E I st σ (runV_ok E I l _ h)

/-- The steps of a function of its own. -/
theorem sim_body (E : Env) (I : Bytes) : ∀ (l : List Step) (M M' : Bytes) (σ : VSt), Chain (Step.Holds E) l M M' → Rep I M σ →
    σ.facts → (l.foldl (fun σ st => Step.val1 E I st σ) σ).ok →
    Rep I M' (l.foldl (fun σ st => Step.val1 E I st σ) σ) ∧ (l.foldl (fun σ st => Step.val1 E I st σ) σ).facts
  | [], M, M', σ, h, R, F, _ => by
    have e : M' = M := h
    rw [e]
    exact ⟨R, F⟩
  | st :: l, M, M', σ, h, R, F, ok => by
    obtain ⟨M1, h1, h2⟩ := h
    obtain ⟨R1, F1⟩ := sim_step E I st M M1 σ h1 R F (foldl1_ok E I l _ ok)
    exact sim_body E I l M1 M' _ h2 R1 F1 ok

theorem sim_one (E : Env) (I : Bytes) (st : Step) (M M' : Bytes) (σ : VSt) (h : Step.Does E st M M') (R : Rep I M σ) (F : σ.facts)
    (ok : (Step.val E I st σ).ok) : Rep I M' (Step.val E I st σ) ∧ (Step.val E I st σ).facts := by
  cases st with
  | part f body => exact sim_body E I body M M' σ h R F ok
  | _ => exact sim_step E I _ M M' σ h R F ok

/-- **The bridge.** Where the memory represents the values and what they found holds, the steps taken on the memory leave a memory that
represents the steps run over the values, and what those found holds, wherever every step found known what it reads. -/
theorem sim (E : Env) (I : Bytes) : Simulates E I := by
  intro steps
  induction steps with
  | nil =>
    intro M M' σ h R F _
    have e : M' = M := h
    rw [e]
    exact ⟨R, F⟩
  | cons st rest ih =>
    intro M M' σ h R F ok
    obtain ⟨M1, h1, h2⟩ := h
    obtain ⟨R1, F1⟩ := sim_one E I st M M1 σ h1 R F (runV_ok E I rest _ ok)
    exact ih M1 M' _ h2 R1 F1 ok

#assert_std_axioms SolanaLift.LastProof.sim

end SolanaLift.LastProof
