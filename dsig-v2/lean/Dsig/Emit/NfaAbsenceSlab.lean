-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Automata.SemiringNfa
import Dsig.Compiler.SlabDsl
import Dsig.Prelude.CollisionIn
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Emit.NfaAbsenceSlab` — a committed word is outside an automaton's language

`nfaAbsenceCircuit A L` is a word circuit for a fixed NFA `A : Nfa (Fin σ) n` and words of at most
`64 L` letters. Its public words are a `TurboSHAKE256` commitment `wordCommit L w salt`; a
satisfying trace holds a word that opens it and is not in `A.Lang`.

The automaton is laid out by position: bit `p` of a letter's (or a state's) words says whether
position `p` holds the letter (or the state is in the set before position `p`). One AND row then
treats 64 positions, and "the next position" is a shift, so it costs no row.

* A letter's words are disjoint from the earlier letters' (`oneHotRow`), and the positions that hold
  a letter are an initial segment (`prefixRow`), so the letter words are those of one word.
* The state sets start above `A.init`, are closed under every edge at a position that holds its
  letter and under the identity at one that holds none, and end free of accepting states: the
  certificate of `Dsig.Automata.checkNfaUpperSubset`. The automaton is not determinised.
* `wordCommit` chains one-block `TurboSHAKE256` calls over the letter words, twelve a block, from
  the salt; every call is in the circuit.

`nfaAbsence_sound` is the meaning of a satisfying trace, `wordCommit_binding` says two openings of
one commitment agree or two of the blocks they hash collide, and `nfaAbsence_opened` puts them
together for a commitment whose opening is known.
-/

namespace Dsig.Emit.NfaSlab

open Dsig.Automata
open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl (turboShake1Block32 turboShake1Block32_length)

set_option autoImplicit false

/-! ## The commitment -/

/-- The word whose bit `i` is `f i`. -/
def laneWord (f : Nat → Bool) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map f)).cast (by simp)

theorem laneWord_bit (f : Nat → Bool) (i : Nat) (hi : i < 64) : (laneWord f).getLsbD i = f i := by
  rw [laneWord, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD, hi]

/-- The words of `w`'s letters: bit `b` of word `x * L + l` says that position `64 l + b` holds `x`. -/
def letterWords {σ : Nat} (L : Nat) (w : List (Fin σ)) : List (BitVec 64) :=
  (List.range (σ * L)).map fun i =>
    laneWord fun b => decide ((w[64 * (i % L) + b]?).map Fin.val = some (i / L))

/-- `"NFAW/v1"`: with the chain's four words and twelve letter words, one full block of 135 bytes. -/
def wordTag : List UInt8 := [0x4E, 0x46, 0x41, 0x57, 0x2F, 0x76, 0x31]

/-- One-block `TurboSHAKE256` under the commitment's tag, 32 bytes. -/
def wordHash (m : List (BitVec 64)) : List (BitVec 64) := turboShake1Block32 wordTag m

/-- Letter words `12 b .. 12 b + 12`, fewer in the last block. -/
def chunk {α : Type} (ws : List α) (b : Nat) : List α := (ws.drop (12 * b)).take 12

def blockCount (σ L : Nat) : Nat := (σ * L + 11) / 12

/-- The chain after `b` blocks of `ws`, from `salt`. -/
def chain (ws salt : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => salt
  | b + 1 => wordHash (chain ws salt b ++ chunk ws b)

/-- The commitment to `w` (at most `64 L` letters) under a salt of four words. -/
def wordCommit {σ : Nat} (L : Nat) (w : List (Fin σ)) (salt : List (BitVec 64)) : List (BitVec 64) :=
  chain (letterWords L w) salt (blockCount σ L)

/-- The messages `wordCommit L w salt` hashes. -/
def commitBlocks {σ : Nat} (L : Nat) (w : List (Fin σ)) (salt : List (BitVec 64)) :
    List (List (BitVec 64)) :=
  (List.range (blockCount σ L)).map fun b => chain (letterWords L w) salt b ++ chunk (letterWords L w) b

theorem chain_length {ws salt : List (BitVec 64)} (h : salt.length = 4) : ∀ b, (chain ws salt b).length = 4
  | 0 => h
  | _ + 1 => rfl

/-! ### Binding -/

/-- Two chains of one length with equal ends hash the same blocks from the same salt, or two of
their blocks collide. -/
theorem chain_binding {us vs s t : List (BitVec 64)} (hs : s.length = 4) (ht : t.length = 4) :
    ∀ B, chain us s B = chain vs t B →
      (s = t ∧ ∀ b, b < B → chunk us b = chunk vs b) ∨
      CollisionIn wordHash
        ((List.range B).map (fun b => chain us s b ++ chunk us b) ++
          (List.range B).map (fun b => chain vs t b ++ chunk vs b))
  | 0, h => .inl ⟨h, fun _ hb => absurd hb (Nat.not_lt_zero _)⟩
  | B + 1, h => by
    have hu : chain us s B ++ chunk us B ∈
        (List.range (B + 1)).map (fun b => chain us s b ++ chunk us b) :=
      List.mem_map.2 ⟨B, List.mem_range.2 (Nat.lt_succ_self B), rfl⟩
    have hv : chain vs t B ++ chunk vs B ∈
        (List.range (B + 1)).map (fun b => chain vs t b ++ chunk vs b) :=
      List.mem_map.2 ⟨B, List.mem_range.2 (Nat.lt_succ_self B), rfl⟩
    rcases eq_or_collisionIn (H := wordHash) (List.mem_append_left _ hu) (List.mem_append_right _ hv) h with
      he | hc
    · have hsplit := List.append_inj he ((chain_length hs B).trans (chain_length ht B).symm)
      rcases chain_binding hs ht B hsplit.1 with ⟨hst, hb⟩ | hc
      · refine .inl ⟨hst, fun b hlt => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h' | rfl
        · exact hb b h'
        · exact hsplit.2
      · refine .inr (hc.mono fun x hx => ?_)
        rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        · exact List.mem_append_left _ (List.mem_map.2 ⟨b, List.mem_range.2 (by have := List.mem_range.1 hb; omega), rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.2 ⟨b, List.mem_range.2 (by have := List.mem_range.1 hb; omega), rfl⟩)
    · exact .inr hc

theorem eq_of_chunks {us vs : List (BitVec 64)} {m : Nat} (hu : us.length = m) (hv : vs.length = m)
    (h : ∀ b, b < (m + 11) / 12 → chunk us b = chunk vs b) : us = vs := by
  apply List.ext_getElem? ; intro i
  by_cases hi : i < m
  · have hc := congrArg (·[i % 12]?) (h (i / 12) (by omega))
    simp only [chunk, List.getElem?_take, List.getElem?_drop, Nat.mod_lt i (show 0 < 12 by decide), ite_true,
      Nat.div_add_mod] at hc
    exact hc
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem letterWords_length {σ : Nat} (L : Nat) (w : List (Fin σ)) : (letterWords L w).length = σ * L := by
  simp [letterWords]

/-- The letter words determine the word. -/
theorem letterWords_inj {σ L : Nat} {u v : List (Fin σ)} (hu : u.length ≤ 64 * L) (hv : v.length ≤ 64 * L)
    (h : letterWords L u = letterWords L v) : u = v := by
  apply List.ext_getElem?; intro p
  by_cases hp : p < 64 * L
  · have hL : 0 < L := by omega
    have key : ∀ x : Fin σ, u[p]? = some x ↔ v[p]? = some x := by
      intro x
      have hi : x.val * L + p / 64 < σ * L := by
        have h1 : (x.val + 1) * L ≤ σ * L := Nat.mul_le_mul_right L x.isLt
        have h2 : p / 64 < L := by omega
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hm : (x.val * L + p / 64) % L = p / 64 := by
        rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
      have hd : (x.val * L + p / 64) / L = x.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hw := congrArg (fun l => (l[x.val * L + p / 64]?.getD 0#64).getLsbD (p % 64)) h
      simp only [letterWords, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some,
        laneWord_bit _ _ (Nat.mod_lt p (show 0 < 64 by decide)), hm, hd, Nat.div_add_mod] at hw
      have toFin : ∀ l : List (Fin σ), (l[p]?).map Fin.val = some x.val ↔ l[p]? = some x := by
        intro l
        cases l[p]? with
        | none => simp
        | some y => simp [Fin.ext_iff]
      rw [← toFin u, ← toFin v]
      exact decide_eq_decide.1 hw
    cases hup : u[p]? with
    | some x => exact ((key x).1 hup).symm
    | none =>
      cases hvp : v[p]? with
      | none => rfl
      | some x => exact absurd ((key x).2 hvp) (by simp [hup])
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Two openings of one commitment are one opening, or two of the blocks they hash collide. -/
theorem wordCommit_binding {σ L : Nat} {u v : List (Fin σ)} {s t : List (BitVec 64)}
    (hu : u.length ≤ 64 * L) (hv : v.length ≤ 64 * L) (hs : s.length = 4) (ht : t.length = 4)
    (h : wordCommit L u s = wordCommit L v t) :
    (u = v ∧ s = t) ∨ CollisionIn wordHash (commitBlocks L u s ++ commitBlocks L v t) := by
  rcases chain_binding hs ht _ h with ⟨hst, hb⟩ | hc
  · exact .inl ⟨letterWords_inj hu hv
      (eq_of_chunks (letterWords_length L u) (letterWords_length L v) hb), hst⟩
  · exact .inr hc

/-! ## The circuit -/

section Layout
variable (σ n L : Nat)

/-- The salt is words `0 .. 3`; letter `x`'s words follow. -/
def letterIdx (x l : Nat) : Nat := 4 + (x * L + l)
/-- State `q`'s words: `L` for the sets before each position, and one more for the last set. -/
def setIdx (q l : Nat) : Nat := 4 + σ * L + (q * (L + 1) + l)
/-- `state q ∧ letter x`, letter `σ` standing for "no letter". -/
def moveIdx (q x l : Nat) : Nat := 4 + σ * L + n * (L + 1) + ((q * (σ + 1) + x) * L + l)
/-- The 325 state words of hash block `b`. -/
def slotIdx (b : Nat) : Nat := 4 + σ * L + n * (L + 1) + n * (σ + 1) * L + 325 * b
/-- Word `j` of the chain after `b` blocks. -/
def chainIdx : Nat → Nat → Nat
  | 0, j => j
  | b + 1, j => slotIdx σ n L b + 300 + j

/-- `⊕_{x < m} op (word (idx x))`. -/
def sumLin (m : Nat) (idx : Nat → Nat) (op : SlabShiftOp) : SlabLin :=
  ⟨0#64, (List.range m).map fun x => (idx x, op)⟩

def usedLin (l : Nat) : SlabLin := sumLin σ (fun x => letterIdx L x l) .id

/-- Bit `b`: position `64 l + b + 1` holds a letter. -/
def nextUsedLin (l : Nat) : SlabLin :=
  (sumLin σ (fun x => letterIdx L x l) (.srl 1)).xor
    (if l + 1 < L then sumLin σ (fun x => letterIdx L x (l + 1)) (.sll 63) else SlabLin.zero)

/-- Bit `b`: state `r` is in the set after position `64 l + b`. -/
def nextSetLin (r l : Nat) : SlabLin :=
  (SlabLin.shift (setIdx σ L r l) (.srl 1)).xor (SlabLin.shift (setIdx σ L r (l + 1)) (.sll 63))

def selLin (x l : Nat) : SlabLin :=
  if x < σ then SlabLin.word (letterIdx L x l) else (usedLin σ L l).not

def oneHotRow (x l : Nat) : SlabAndRow :=
  ⟨SlabLin.word (letterIdx L x l), sumLin x (fun y => letterIdx L y l) .id, SlabLin.zero⟩

def prefixRow (l : Nat) : SlabAndRow := ⟨nextUsedLin σ L l, (usedLin σ L l).not, SlabLin.zero⟩

def moveRow (q x l : Nat) : SlabAndRow :=
  ⟨SlabLin.word (setIdx σ L q l), selLin σ L x l, SlabLin.word (moveIdx σ n L q x l)⟩

def closeRow (q x r l : Nat) : SlabAndRow :=
  ⟨SlabLin.word (moveIdx σ n L q x l), (nextSetLin σ L r l).not, SlabLin.zero⟩

def initRow (q : Nat) : SlabAndRow := ⟨SlabLin.const 1#64, (SlabLin.word (setIdx σ L q 0)).not, SlabLin.zero⟩
def finalRow (q : Nat) : SlabAndRow := ⟨SlabLin.const 1#64, SlabLin.word (setIdx σ L q L), SlabLin.zero⟩

def blockMsg (b : Nat) : List Nat :=
  (List.range 4).map (chainIdx σ n L b) ++ (chunk (List.range (σ * L)) b).map (4 + ·)

def hashRows (b : Nat) : List SlabAndRow :=
  (List.range 25).map (absorbRow (slotIdx σ n L b) wordTag (blockMsg σ n L b) 0x1F) ++
    emitTurboShake12OneBlock (slotIdx σ n L b)

end Layout

/-- The moves of the automaton: its edges, and the identity where there is no letter. -/
def movesTo {σ n : Nat} (A : Nfa (Fin σ) n) (q : Fin n) (x : Nat) (r : Fin n) : Bool :=
  if h : x < σ then A.edge q ⟨x, h⟩ r else decide (q = r)

def nfaRows {σ n : Nat} (A : Nfa (Fin σ) n) (L : Nat) : List SlabAndRow :=
  ((List.finRange n).filter A.init).map (fun q => initRow σ L q.val) ++
  ((List.finRange n).filter A.accept).map (fun q => finalRow σ L q.val) ++
  (List.range L).flatMap (fun l =>
    prefixRow σ L l :: (List.range σ).map (fun x => oneHotRow L x l) ++
    (List.finRange n).flatMap (fun q => (List.range (σ + 1)).flatMap fun x =>
      moveRow σ n L q.val x l ::
        ((List.finRange n).filter (movesTo A q x)).map fun r => closeRow σ n L q.val x r.val l))

def nfaAbsenceCircuit {σ n : Nat} (A : Nfa (Fin σ) n) (L : Nat) : SlabCircuit where
  numWords := slotIdx σ n L (blockCount σ L)
  pubIoWords := (List.range 4).map (chainIdx σ n L (blockCount σ L))
  andRows := nfaRows A L ++ (List.range (blockCount σ L)).flatMap (hashRows σ n L)

/-! ## Reading the rows a bit at a time -/

/-- The parity of `f` below `m`. -/
def parityBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | m + 1 => parityBelow f m ^^ f m

theorem sumLin_bit (w : Nat → BitVec 64) (idx : Nat → Nat) (op : SlabShiftOp) (i : Nat) :
    ∀ m, ((sumLin m idx op).eval w).getLsbD i = parityBelow (fun x => (op.eval (w (idx x))).getLsbD i) m
  | 0 => by simp [sumLin, SlabLin.eval, parityBelow]
  | m + 1 => by
    have ih := sumLin_bit w idx op i m
    simp only [sumLin, SlabLin.eval] at ih
    simp only [sumLin, SlabLin.eval, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_xor, ih, parityBelow]

theorem parityBelow_congr {f g : Nat → Bool} : ∀ m, (∀ x, x < m → f x = g x) → parityBelow f m = parityBelow g m
  | 0, _ => rfl
  | m + 1, h => by
    rw [parityBelow, parityBelow, parityBelow_congr m fun x hx => h x (by omega), h m (by omega)]

/-- Where each `f x` is disjoint from the parity of the earlier ones, the parity is "some". -/
theorem parityBelow_iff {f : Nat → Bool} : ∀ m, (∀ x, x < m → (f x && parityBelow f x) = false) →
    (parityBelow f m = true ↔ ∃ x, x < m ∧ f x = true)
  | 0, _ => by simp [parityBelow]
  | m + 1, h => by
    have ih := parityBelow_iff m fun x hx => h x (by omega)
    have hm := h m (by omega)
    rw [parityBelow]
    constructor
    · intro hp
      cases hf : f m
      · rw [hf, Bool.xor_false] at hp
        obtain ⟨x, hx, hfx⟩ := ih.1 hp
        exact ⟨x, by omega, hfx⟩
      · exact ⟨m, by omega, hf⟩
    · rintro ⟨x, hx, hfx⟩
      by_cases hxm : x = m
      · subst hxm; rw [hfx, Bool.true_and] at hm; rw [hm, hfx]; rfl
      · have hp := ih.2 ⟨x, by omega, hfx⟩
        rw [hp, Bool.and_true] at hm; rw [hp, hm]; rfl

theorem row_zero_bit {a b : SlabLin} {w : Nat → BitVec 64} (h : SlabAndRow.Sat ⟨a, b, SlabLin.zero⟩ w)
    (i : Nat) : ((a.eval w).getLsbD i && (b.eval w).getLsbD i) = false := by
  have h' := congrArg (·.getLsbD i) ((andZero_sat_iff w a b).1 h)
  simpa using h'

theorem not_bit (l : SlabLin) (w : Nat → BitVec 64) {i : Nat} (hi : i < 64) :
    ((l.not).eval w).getLsbD i = !(l.eval w).getLsbD i := by
  rw [eval_not, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]

theorem shift_pair_bit (a b : BitVec 64) {i : Nat} (hi : i < 64) :
    (a >>> 1 ^^^ b <<< 63).getLsbD i = if i + 1 < 64 then a.getLsbD (i + 1) else b.getLsbD 0 := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, Nat.add_comm 1 i]
  by_cases h : i + 1 < 64
  · simp [h, show i < 63 by omega]
  · have : i = 63 := by omega
    subst this; simp

/-! ## The certificate, position by position -/

/-- The word that `g` spells from position `p`, at most `k` letters, up to the first gap. -/
def spell {σ : Nat} (g : Nat → Option (Fin σ)) : Nat → Nat → List (Fin σ)
  | 0, _ => []
  | k + 1, p => match g p with
    | some x => x :: spell g k (p + 1)
    | none => []

theorem spell_length {σ : Nat} (g : Nat → Option (Fin σ)) : ∀ k p, (spell g k p).length ≤ k
  | 0, _ => Nat.le_refl _
  | k + 1, p => by
    rw [spell]
    cases g p with
    | none => exact Nat.zero_le _
    | some x => exact Nat.succ_le_succ (spell_length g k (p + 1))

/-- Where the gaps are closed upwards, `spell` reads `g` back. -/
theorem spell_get {σ : Nat} {g : Nat → Option (Fin σ)} {T : Nat}
    (mono : ∀ p, p + 1 < T → g p = none → g (p + 1) = none) :
    ∀ k p, p + k = T → ∀ i, i < k → (spell g k p)[i]? = g (p + i)
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, p, hT, i, hi => by
    rw [spell]
    cases hg : g p with
    | none =>
      have hnone : ∀ j, p + j < T → g (p + j) = none := by
        intro j
        induction j with
        | zero => exact fun _ => hg
        | succ j ih => exact fun hj => mono (p + j) hj (ih (by omega))
      rw [hnone i (by omega)]; rfl
    | some x =>
      cases i with
      | zero => exact hg.symm
      | succ i =>
        have := spell_get mono k (p + 1) (by omega) i (by omega)
        rw [show p + (i + 1) = p + 1 + i by omega, ← this]; rfl

/-- State sets closed under the moves and free of accepting states at the end keep every state they
hold from accepting what is left of the word. -/
theorem closed_absent {σ n : Nat} (A : Nfa (Fin σ) n) {g : Nat → Option (Fin σ)} {T : Nat}
    {c : Fin n → Nat → Bool} (mono : ∀ p, p + 1 < T → g p = none → g (p + 1) = none)
    (move : ∀ p, p < T → ∀ q x r, g p = some x → c q p = true → A.edge q x r = true → c r (p + 1) = true)
    (stay : ∀ p, p < T → ∀ q, g p = none → c q p = true → c q (p + 1) = true)
    (final : ∀ q, A.accept q = true → c q T = false) :
    ∀ k p, p + k = T → ∀ q, c q p = true → ¬ AcceptsFrom A q (spell g k p)
  | 0, p, hT, q, hc => by
    rintro (ha | _)
    rw [show p = T by omega, final q ha] at hc
    exact Bool.noConfusion hc
  | k + 1, p, hT, q, hc => by
    rw [spell]
    cases hg : g p with
    | some x =>
      rintro (_ | ⟨he, hr⟩)
      exact closed_absent A mono move stay final k (p + 1) (by omega) _ (move p (by omega) q x _ hg hc he) hr
    | none =>
      rintro (ha | _)
      refine closed_absent A mono move stay final k (p + 1) (by omega) q (stay p (by omega) q hg hc) ?_
      have hnil : spell g k (p + 1) = [] := by
        cases k with
        | zero => rfl
        | succ k => rw [spell, mono p (by omega) hg]
      rw [hnil]; exact .done ha

/-! ## What the rows say -/

/-- Bit `p` of the words `base, base + 1, ..`. -/
def bitAt (w : Nat → BitVec 64) (base p : Nat) : Bool := (w (base + p / 64)).getLsbD (p % 64)

theorem bitAt_lane (w : Nat → BitVec 64) (base l i : Nat) (hi : i < 64) :
    bitAt w base (64 * l + i) = (w (base + l)).getLsbD i := by
  rw [bitAt, show (64 * l + i) / 64 = l by omega, show (64 * l + i) % 64 = i by omega]

theorem letterIdx_eq (L x l : Nat) : letterIdx L x l = letterIdx L x 0 + l := by simp only [letterIdx]; omega
theorem setIdx_eq (σ L q l : Nat) : setIdx σ L q l = setIdx σ L q 0 + l := by simp only [setIdx]; omega

section Rows
variable {σ n L : Nat} {A : Nfa (Fin σ) n} {w : Nat → BitVec 64}

/-- Position `p` holds letter `x`. -/
def holds (L : Nat) (w : Nat → BitVec 64) (x p : Nat) : Bool := bitAt w (letterIdx L x 0) p

theorem usedLin_bit {l i : Nat} (hi : i < 64) :
    ((usedLin σ L l).eval w).getLsbD i = parityBelow (fun x => holds L w x (64 * l + i)) σ := by
  rw [usedLin, sumLin_bit]
  exact parityBelow_congr σ fun x _ => by rw [holds, bitAt_lane _ _ _ _ hi, ← letterIdx_eq]; rfl

theorem parityBelow_xor (f g : Nat → Bool) :
    ∀ m, (parityBelow f m ^^ parityBelow g m) = parityBelow (fun x => f x ^^ g x) m
  | 0 => rfl
  | m + 1 => by
    simp only [parityBelow, ← parityBelow_xor f g m]
    cases parityBelow f m <;> cases parityBelow g m <;> cases f m <;> cases g m <;> rfl

theorem nextUsedLin_bit {l i : Nat} (hi : i < 64) (hp : 64 * l + i + 1 < 64 * L) :
    ((nextUsedLin σ L l).eval w).getLsbD i = parityBelow (fun x => holds L w x (64 * l + i + 1)) σ := by
  have one : ∀ x : Nat, (w (letterIdx L x l) >>> 1 ^^^ (if l + 1 < L then w (letterIdx L x (l + 1)) else 0#64) <<< 63).getLsbD i
      = holds L w x (64 * l + i + 1) := by
    intro x
    rw [shift_pair_bit _ _ hi]
    by_cases h : i + 1 < 64
    · rw [ite_eq_left h, holds, Nat.add_assoc, bitAt_lane _ _ _ _ h, ← letterIdx_eq]
    · rw [ite_eq_right h, ite_eq_left (by omega), holds, show 64 * l + i + 1 = 64 * (l + 1) + 0 by omega,
        bitAt_lane _ _ _ _ (by decide), ← letterIdx_eq]
  rw [nextUsedLin, eval_xor, BitVec.getLsbD_xor, sumLin_bit]
  have h2 : ((if l + 1 < L then sumLin σ (fun x => letterIdx L x (l + 1)) (.sll 63) else SlabLin.zero).eval w).getLsbD i
      = parityBelow (fun x => ((if l + 1 < L then w (letterIdx L x (l + 1)) else 0#64) <<< 63).getLsbD i) σ := by
    by_cases h : l + 1 < L
    · simp only [ite_eq_left h]
      rw [sumLin_bit]
      exact parityBelow_congr σ fun x _ => by rw [eval_sll _ _ (by decide)]; rfl
    · simp only [ite_eq_right h, eval_zero]
      have z : ∀ m, parityBelow (fun _ => ((0#64 : BitVec 64) <<< 63).getLsbD i) m = false := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [parityBelow, ih]; simp
      rw [z]; simp
  rw [h2, parityBelow_xor]
  refine parityBelow_congr σ fun x _ => ?_
  rw [← one x, BitVec.getLsbD_xor, eval_srl _ _ (by decide)]; rfl

theorem nextSetLin_bit {r l i : Nat} (hi : i < 64) :
    ((nextSetLin σ L r l).eval w).getLsbD i = bitAt w (setIdx σ L r 0) (64 * l + i + 1) := by
  rw [nextSetLin, eval_xor, eval_shift, eval_shift, eval_srl _ _ (by decide), eval_sll _ _ (by decide)]
  show (w _ >>> 1 ^^^ w _ <<< 63).getLsbD i = _
  rw [shift_pair_bit _ _ hi]
  by_cases h : i + 1 < 64
  · rw [ite_eq_left h, Nat.add_assoc, bitAt_lane _ _ _ _ h, ← setIdx_eq]
  · rw [ite_eq_right h, show 64 * l + i + 1 = 64 * (l + 1) + 0 by omega, bitAt_lane _ _ _ _ (by decide), ← setIdx_eq]

/-- The letter at position `p`. -/
def letterAt (σ L : Nat) (w : Nat → BitVec 64) (p : Nat) : Option (Fin σ) :=
  (List.finRange σ).find? fun x => holds L w x.val p

variable (hsat : ∀ r ∈ nfaRows A L, r.Sat w)
include hsat

theorem lane_rows {l : Nat} (hl : l < L) {r : SlabAndRow}
    (hr : r ∈ prefixRow σ L l :: (List.range σ).map (fun x => oneHotRow L x l) ++
      (List.finRange n).flatMap (fun q => (List.range (σ + 1)).flatMap fun x =>
        moveRow σ n L q.val x l ::
          ((List.finRange n).filter (movesTo A q x)).map fun r => closeRow σ n L q.val x r.val l)) :
    r.Sat w :=
  hsat r (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, hr⟩))

theorem oneHot {p : Nat} (hp : p < 64 * L) :
    ∀ x, x < σ → (holds L w x p && parityBelow (fun y => holds L w y p) x) = false := by
  intro x hx
  have hi : p % 64 < 64 := Nat.mod_lt _ (by decide)
  have hrow := lane_rows hsat (l := p / 64) (by omega)
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, List.mem_range.2 hx, rfl⟩)))
  have hb := row_zero_bit hrow (p % 64)
  rw [eval_word, sumLin_bit] at hb
  rw [holds, bitAt, ← letterIdx_eq]
  rw [← hb]
  congr 1
  exact parityBelow_congr x fun y _ => by rw [holds, bitAt, ← letterIdx_eq]; rfl

theorem used_iff {p : Nat} (hp : p < 64 * L) :
    parityBelow (fun x => holds L w x p) σ = true ↔ ∃ x, x < σ ∧ holds L w x p = true :=
  parityBelow_iff σ (oneHot hsat hp)

omit hsat in
theorem letterAt_none {p : Nat} : letterAt σ L w p = none ↔ ¬ ∃ x, x < σ ∧ holds L w x p = true := by
  rw [letterAt, List.find?_eq_none]
  constructor
  · rintro h ⟨x, hx, hh⟩
    exact h ⟨x, hx⟩ (List.mem_finRange _) hh
  · exact fun h x _ hh => h ⟨x.val, x.isLt, hh⟩

theorem letterAt_some {p : Nat} (hp : p < 64 * L) (x : Fin σ) :
    letterAt σ L w p = some x ↔ holds L w x.val p = true := by
  constructor
  · exact fun h => List.find?_some (p := fun x : Fin σ => holds L w x.val p) h
  · intro hx
    cases hg : letterAt σ L w p with
    | none => exact absurd ⟨x.val, x.isLt, hx⟩ (letterAt_none.1 hg)
    | some y =>
      have hy : holds L w y.val p = true :=
        List.find?_some (p := fun x : Fin σ => holds L w x.val p) hg
      have lt : ∀ a b : Fin σ, holds L w a.val p = true → holds L w b.val p = true → ¬ a.val < b.val := by
        intro a b ha hb hab
        have h1 := oneHot hsat hp b.val b.isLt
        have h2 := (parityBelow_iff (f := fun y => holds L w y p) b.val
          fun z hz => oneHot hsat hp z (Nat.lt_trans hz b.isLt)).2 ⟨a.val, hab, ha⟩
        rw [hb, h2] at h1; exact Bool.noConfusion h1
      have := lt x y hx hy
      have := lt y x hy hx
      exact congrArg some (Fin.ext (by omega))

theorem letterAt_mono (p : Nat) (hp : p + 1 < 64 * L) (h : letterAt σ L w p = none) :
    letterAt σ L w (p + 1) = none := by
  have hi : p % 64 < 64 := Nat.mod_lt _ (by decide)
  have he : 64 * (p / 64) + p % 64 = p := Nat.div_add_mod p 64
  have hrow := lane_rows hsat (l := p / 64) (by omega)
    (List.mem_append_left _ (List.mem_cons_self ..))
  have hb := row_zero_bit hrow (p % 64)
  rw [not_bit _ _ hi, usedLin_bit hi, nextUsedLin_bit hi (by omega), he] at hb
  rw [letterAt_none] at h ⊢
  rw [← used_iff hsat (by omega)] at h
  rw [← used_iff hsat (by omega)]
  intro hn
  rw [hn, Bool.eq_false_iff.2 h] at hb
  exact Bool.noConfusion hb

theorem closed {p : Nat} (hp : p < 64 * L) {q r : Fin n} {x : Nat} (hx : x < σ + 1)
    (hm : movesTo A q x r = true) (hc : bitAt w (setIdx σ L q.val 0) p = true)
    (hs : ((selLin σ L x (p / 64)).eval w).getLsbD (p % 64) = true) :
    bitAt w (setIdx σ L r.val 0) (p + 1) = true := by
  have hi : p % 64 < 64 := Nat.mod_lt _ (by decide)
  have he : 64 * (p / 64) + p % 64 = p := Nat.div_add_mod p 64
  have mem : ∀ row, row ∈ moveRow σ n L q.val x (p / 64) ::
      ((List.finRange n).filter (movesTo A q x)).map (fun r => closeRow σ n L q.val x r.val (p / 64)) → row.Sat w :=
    fun row hr => lane_rows hsat (l := p / 64) (by omega)
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, List.mem_finRange q,
        List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, hr⟩⟩))
  have h1 := congrArg (·.getLsbD (p % 64)) (mem _ (List.mem_cons_self ..))
  have h2 := row_zero_bit (mem _ (List.mem_cons_of_mem _
    (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨List.mem_finRange r, hm⟩, rfl⟩))) (p % 64)
  rw [not_bit _ _ hi, nextSetLin_bit hi, he, eval_word] at h2
  simp only [moveRow, eval_word, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, hs, Bool.and_true] at h1
  rw [bitAt, ← setIdx_eq] at hc
  rw [hc, Bool.true_xor, Bool.not_eq_false'] at h1
  rw [h1, Bool.true_and, Bool.not_eq_false'] at h2
  exact h2

/-- The word the letters spell is not in the language, and the letter words are its own. -/
theorem nfaRows_sound : ¬ A.Lang (spell (letterAt σ L w) (64 * L) 0) := by
  rintro ⟨q, hq, ha⟩
  refine closed_absent A (c := fun q p => bitAt w (setIdx σ L q.val 0) p) (letterAt_mono hsat) ?_ ?_ ?_
    (64 * L) 0 (Nat.zero_add _) q ?_ ha
  · intro p hp q x r hg hc he
    refine closed hsat hp (Nat.lt_succ_of_lt x.isLt) (by rw [movesTo, dite_eq_left x.isLt]; exact he) hc ?_
    rw [selLin, ite_eq_left x.isLt, eval_word]
    have := (letterAt_some hsat hp x).1 hg
    rwa [holds, bitAt, ← letterIdx_eq] at this
  · intro p hp q hg hc
    refine closed hsat hp (Nat.lt_succ_self σ) (by rw [movesTo, dite_eq_right (Nat.lt_irrefl σ)]; exact decide_eq_true rfl) hc ?_
    have hi : p % 64 < 64 := Nat.mod_lt _ (by decide)
    rw [selLin, ite_eq_right (Nat.lt_irrefl σ), not_bit _ _ hi, usedLin_bit hi, Nat.div_add_mod, Bool.not_eq_true']
    exact Bool.eq_false_iff.2 fun h => letterAt_none.1 hg ((used_iff hsat hp).1 h)
  · intro q hq
    have hrow := hsat _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨List.mem_finRange q, hq⟩, rfl⟩)))
    have hb := row_zero_bit hrow 0
    rw [eval_const, eval_word, setIdx_eq] at hb
    show bitAt w _ (64 * L) = false
    rw [show 64 * L = 64 * L + 0 from rfl, bitAt_lane _ _ _ _ (by decide)]
    simpa using hb
  · have hrow := hsat _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨List.mem_finRange q, hq⟩, rfl⟩)))
    have hb := row_zero_bit hrow 0
    rw [eval_const, not_bit _ _ (by decide), eval_word] at hb
    show bitAt w _ 0 = true
    simpa [bitAt] using hb

theorem letterWords_spell :
    (List.range (σ * L)).map (fun i => w (4 + i)) = letterWords L (spell (letterAt σ L w) (64 * L) 0) := by
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.1 hi
  have hL : 0 < L := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have hx : i / L < σ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
  have hl : i % L < L := Nat.mod_lt _ hL
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hp : 64 * (i % L) + b < 64 * L := by omega
  rw [laneWord_bit _ _ hb, spell_get (letterAt_mono hsat) (64 * L) 0 (Nat.zero_add _) _ hp, Nat.zero_add]
  have h1 : (w (4 + i)).getLsbD b = holds L w (i / L) (64 * (i % L) + b) := by
    rw [holds, bitAt_lane _ _ _ _ hb, ← letterIdx_eq, letterIdx, Nat.mul_comm (i / L) L, Nat.div_add_mod]
  have h2 := letterAt_some hsat hp ⟨i / L, hx⟩
  rw [h1, Bool.eq_iff_iff, decide_eq_true_iff, ← h2]
  cases letterAt σ L w (64 * (i % L) + b) with
  | none => simp
  | some y => simp [Fin.ext_iff]

end Rows

/-- A hash block's rows: its output words are the hash of its message words. -/
theorem hashRows_sound {σ n L b : Nat} {w : Nat → BitVec 64} (h : ∀ r ∈ hashRows σ n L b, r.Sat w) :
    (List.range 4).map (fun j => w (chainIdx σ n L (b + 1) j)) = wordHash ((blockMsg σ n L b).map w) := by
  have hin := fun j (hj : j < 25) => (absorbRow_sat_iff w _ _ _ _ j).1
    (h _ (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
  have hr := (turboShake12OneBlock_sat_iff _ w).1 fun r hr => h r (List.mem_append_right _ hr)
  have out : ∀ m, m < 25 → w (slotIdx σ n L b + 300 + m) =
      turboShakeOut (wordTag ++ ((blockMsg σ n L b).map w).flatMap le8) 0x1F m := fun m hm =>
    (rounds_of_rel _ w hr 12 (Nat.le_refl _) m hm).trans (keccakRounds_congr hin 12 m hm)
  show [w (slotIdx σ n L b + 300 + 0), w (slotIdx σ n L b + 300 + 1), w (slotIdx σ n L b + 300 + 2),
    w (slotIdx σ n L b + 300 + 3)] = _
  rw [out 0 (by decide), out 1 (by decide), out 2 (by decide), out 3 (by decide)]
  rfl

theorem chainRows_sound {σ n L : Nat} {w : Nat → BitVec 64} {ws : List (BitVec 64)}
    (hws : (List.range (σ * L)).map (fun i => w (4 + i)) = ws) :
    ∀ B, (∀ b, b < B → ∀ r ∈ hashRows σ n L b, r.Sat w) →
      (List.range 4).map (fun j => w (chainIdx σ n L B j)) = chain ws ((List.range 4).map w) B
  | 0, _ => rfl
  | B + 1, h => by
    rw [hashRows_sound (h B (Nat.lt_succ_self B)), chain, blockMsg, List.map_append, List.map_map, List.map_map,
      ← chainRows_sound hws B fun b hb => h b (by omega), ← hws]
    simp only [chunk, List.map_take, List.map_drop]
    rfl

/-! ## The theorems -/

/-- The word a trace holds: its letters up to the first position without one. -/
def traceWord (σ L : Nat) (w : Nat → BitVec 64) : List (Fin σ) := spell (letterAt σ L w) (64 * L) 0

/-- The salt a trace holds. -/
def traceSalt (w : Nat → BitVec 64) : List (BitVec 64) := (List.range 4).map w

theorem traceWord_length (σ L : Nat) (w : Nat → BitVec 64) : (traceWord σ L w).length ≤ 64 * L :=
  spell_length _ _ _

/-- **A satisfying trace holds a word that opens the public commitment and is not in the language.** -/
theorem nfaAbsence_sound {σ n : Nat} {A : Nfa (Fin σ) n} {L : Nat} {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (h : (nfaAbsenceCircuit A L).Sat pubIo w) :
    pubIo = wordCommit L (traceWord σ L w) (traceSalt w) ∧ ¬ A.Lang (traceWord σ L w) := by
  obtain ⟨hlen, hpub, hrows, -, -⟩ := h
  have hall : ∀ r ∈ (nfaAbsenceCircuit A L).andRows, r.Sat w := fun r hr => hrows r (List.mem_append_right _ hr)
  have hnfa : ∀ r ∈ nfaRows A L, r.Sat w := fun r hr => hall r (List.mem_append_left _ hr)
  have hhash : ∀ b, b < blockCount σ L → ∀ r ∈ hashRows σ n L b, r.Sat w := fun b hb r hr =>
    hall r (List.mem_append_right _ (List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, hr⟩))
  refine ⟨?_, nfaRows_sound hnfa⟩
  rw [wordCommit, traceSalt, traceWord, ← chainRows_sound (letterWords_spell hnfa) _ hhash]
  have hl4 : (nfaAbsenceCircuit A L).pubIoWords.length = 4 := by simp [nfaAbsenceCircuit]
  apply List.ext_getElem
  · simp [hlen, hl4]
  · intro k hk _
    rw [← hpub k hk (by omega)]
    simp [nfaAbsenceCircuit]

/-- **For a commitment to a known word** `v`: a satisfying trace shows that `v` is not in the
language, or a block hashed in opening the commitment to `v` and one hashed in the trace collide. -/
theorem nfaAbsence_opened {σ n : Nat} {A : Nfa (Fin σ) n} {L : Nat} {v : List (Fin σ)} {t : List (BitVec 64)}
    {w : Nat → BitVec 64} (hv : v.length ≤ 64 * L) (ht : t.length = 4)
    (h : (nfaAbsenceCircuit A L).Sat (wordCommit L v t) w) :
    ¬ A.Lang v ∨ CollisionIn wordHash
      (commitBlocks L v t ++ commitBlocks L (traceWord σ L w) (traceSalt w)) := by
  obtain ⟨he, hn⟩ := nfaAbsence_sound h
  rcases wordCommit_binding hv (traceWord_length σ L w) ht rfl he with ⟨hvw, -⟩ | hc
  · exact .inl (hvw ▸ hn)
  · exact .inr hc

/-! ## Instances -/

/-- `(a|b)* a (a|b)^k`: the `k`-th letter from the end is `a` (`0`). `k + 2` states; its minimal
DFA has `2^(k+1)` states. -/
def kthFromEndNfa (k : Nat) : Nfa (Fin 2) (k + 2) where
  init q := q.val == 0
  accept q := q.val == k + 1
  edge q x r :=
    (q.val == 0 && r.val == 0) ||
    (q.val == 0 && x.val == 0 && r.val == 1) ||
    (1 ≤ q.val && q.val ≤ k && r.val == q.val + 1)

/-- A secret-scanner blocklist over a 5-class alphabet: any occurrence of `A K I A` followed
by at least four key characters. Classes: `0 = 'A'`, `1 = 'K'`, `2 = 'I'`, `3` = other
`[A-Z0-9]`, `4` = anything else. States: `0` scanning, `1..4` matched `A`, `AK`, `AKI`,
`AKIA`, `5..8` key characters, `8` sticky accept. -/
def akiaNfa : Nfa (Fin 5) 9 where
  init q := q.val == 0
  accept q := q.val == 8
  edge q x r :=
    let keyChar := x.val ≤ 3
    (q.val == 0 && r.val == 0) ||
    (q.val == 0 && x.val == 0 && r.val == 1) ||
    (q.val == 1 && x.val == 1 && r.val == 2) ||
    (q.val == 2 && x.val == 2 && r.val == 3) ||
    (q.val == 3 && x.val == 0 && r.val == 4) ||
    (4 ≤ q.val && q.val ≤ 7 && keyChar && r.val == q.val + 1) ||
    (q.val == 8 && r.val == 8)

/-- Every word a row reads is a word of the circuit. -/
def rowsInRange (c : SlabCircuit) : Bool :=
  c.pubIoWords.all (· < c.numWords) && c.andRows.all fun r =>
    [r.a, r.b, r.c].all fun l => l.terms.all (·.1 < c.numWords)

def nfaKth20Circuit : SlabCircuit := nfaAbsenceCircuit (kthFromEndNfa 20) 1
def nfaAkiaCircuit : SlabCircuit := nfaAbsenceCircuit akiaNfa 2

#guard rowsInRange nfaKth20Circuit && rowsInRange nfaAkiaCircuit

def slbcArtifacts : List (String × ByteArray) :=
  [("nfa_absence_kth20.slbc", encodeSlabCircuitSlbc nfaKth20Circuit),
   ("nfa_absence_akia.slbc", encodeSlabCircuitSlbc nfaAkiaCircuit)]

#assert_std_axioms Dsig.Emit.NfaSlab.nfaAbsence_sound Dsig.Emit.NfaSlab.nfaAbsence_opened

end Dsig.Emit.NfaSlab
