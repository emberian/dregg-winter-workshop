-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.WorkSound

/-! # The duplex calls of a recorded transcript

The Keccak segment of a cycle key holds the permutation calls of its children's transcripts: call `p` has its input in the
words from `32 p` and its output in the words from `out + 32 p`. A tape holds several duplexes one after another. A call that
starts one begins from the zero state.

* `links`: the capacity words 17 to 24 of a call are those of the previous call's output, and zero where a duplex starts. The
  zero is input word 25 of call 0, which the Keccak coprocessor makes zero (bits 1,600 to 2,047 of an input).
  Parameters: number of calls, `out`, number of starts, then the starts, 0 first.
* `state`: the state after `prior` calls, linked to 25 words of a data segment. Parameters: `out`, `prior`, the first word.
* `work`: the low bits of the grinding draw are zero. Parameters: its word, the mask.

The rate words are not linked: one identity of the unified argument (`TranscriptCheckSpec`) compares them with the absorbed
words. `Absorbs` is what that identity states of the words. `calls_sound`: with it, the links and the permutation, every
output is the duplex call of the previous state on the absorbed block. `PanZk.Zkvm.CycleTape` goes from there to the draws of
the native duplex. -/
namespace Dsig.Sheetpan.Tape

open Gen
open WorkSound (word_mem link_mem mem_range_one mem_range)
set_option autoImplicit false

def p (i : Nat) : Ex := .param (.lit i)

/-- Start `i`, with `i` the innermost loop variable, and the end of its duplex: the next start or the number of calls. -/
def startE : Ex := .param (3 + .var 0)
def nextE : Ex := .ite (.lt (.var 0 + 1) (p 2)) (.param (3 + (.var 0 + 1))) (p 0)

def zero : TLink :=
  { srcSeg := 0, srcBase := 25, dstSeg := 0, dstBase := 32 * startE,
    pairs := .range 8 (.one (0, 17 + .var 0)), copy := false }

def chain : TLink :=
  { srcSeg := 0, srcBase := p 1 + 32 * startE, srcStride := 5, dstSeg := 0, dstBase := 32 * (startE + 1), dstStride := 5,
    count := nextE - startE - 1, pairs := .range 8 (.one (17 + .var 0, 17 + .var 0)), copy := false }

def links : Tmpl :=
  .app (.range (p 2) (.one (.link zero)))
    (.range (p 2) (.when (.lt (startE + 1) nextE) (.one (.link chain))))

def stateLink : TLink :=
  { srcSeg := 0, srcBase := p 0 + 32 * (p 1 - 1), dstSeg := 1, dstBase := p 2,
    pairs := .range 25 (.one (.var 0, .var 0)), copy := false }

def state : Tmpl := .one (.link stateLink)

def workRegion : TWRegion :=
  { seg := 0, laneVars := 11, wordVars := 5,
    rows := .one { start := p 0 / 32, count := 1, a := { terms := .one { word := p 0 % 32 } }, b := { const := p 1 } } }

def work : Tmpl := .one (.word workRegion)

/-! ## The meaning of the links -/

section sound
variable (seg : Nat → Seg)

/-- Start `i` of the list, and the end of its duplex. -/
def st (starts : List Nat) (i : Nat) : Nat := starts.getD i 0
def nxt (n : Nat) (starts : List Nat) (i : Nat) : Nat := if i + 1 < starts.length then st starts (i + 1) else n

def params (n out : Nat) (starts : List Nat) : List Nat := n :: out :: starts.length :: starts

theorem start_eval (n out : Nat) (starts : List Nat) (i : Nat) (env : List Nat) :
    startE.eval (params n out starts) (i :: env) = st starts i := by
  simp [startE, params, Ex.eval, st, show 3 + i = i + 3 by omega]

theorem next_eval (n out : Nat) (starts : List Nat) (i : Nat) (env : List Nat) :
    nextE.eval (params n out starts) (i :: env) = nxt n starts i := by
  simp only [nextE, params, p, Ex.eval, nxt, st, eval_add, eval_ofNat, List.getD_cons_zero, List.getD_cons_succ]
  rw [show 3 + (i + 1) = i + 1 + 3 by omega]
  by_cases h : i + 1 < starts.length <;> simp [h]

/-- Every call lies in the duplex of one start. -/
theorem covered (n : Nat) (starts : List Nat) (h0 : st starts 0 = 0) (hs : 0 < starts.length) (q : Nat) (hq : q < n) :
    ∃ i < starts.length, st starts i ≤ q ∧ q < nxt n starts i := by
  have aux : ∀ k, k < starts.length →
      (∃ i < starts.length, st starts i ≤ q ∧ q < nxt n starts i) ∨ st starts k ≤ q := by
    intro k
    induction k with
    | zero => intro _; right; omega
    | succ k ih =>
      intro hk
      rcases ih (by omega) with h | h
      · exact .inl h
      · by_cases hl : q < nxt n starts k
        · exact .inl ⟨k, by omega, h, hl⟩
        · right
          simp only [nxt, hk, ite_true] at hl
          omega
  rcases aux (starts.length - 1) (by omega) with h | h
  · exact h
  · refine ⟨starts.length - 1, by omega, h, ?_⟩
    rw [nxt, ite_eq_right (by omega)]
    exact hq

variable {seg}

/-- The capacity words of every call: those of the previous output, or the zero word where a duplex starts. -/
theorem capacity (n out : Nat) (starts : List Nat) (h0 : st starts 0 = 0) (hs : 0 < starts.length)
    (h : (links.piece (params n out starts)).Linked seg) (q : Nat) (hq : q < n) (j : Nat) (hj : j < 8) :
    seg 0 (32 * q + (17 + j)) =
      if q ∈ starts then seg 0 25 else seg 0 (out + 32 * (q - 1) + (17 + j)) := by
  let ps := params n out starts
  have hlen : (p 2).eval ps [] = starts.length := by simp [ps, params, p, Ex.eval]
  split
  · next hm =>
    obtain ⟨i, hi, hg⟩ := List.getElem_of_mem hm
    have hst : st starts i = q := by simp [st, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hg]
    have m : Item.link (zero.inst ps [i]) ∈ (links.piece ps).items := by
      simp only [Tmpl.piece, links, Many.eval]
      exact List.mem_append_left _ (List.mem_flatMap.2
        ⟨i, List.mem_range.2 (by rw [hlen]; exact hi), List.mem_singleton.2 rfl⟩)
    have e := h _ (link_mem m) 0 (Nat.zero_lt_succ 0) _
      (mem_range_one pairInst ps [i] 8 ((0 : Ex), 17 + .var 0) j hj)
    have hb : (zero.inst ps [i]).dstBase = 32 * q := by
      change 32 * startE.eval ps [i] = 32 * q
      rw [start_eval, hst]
    rw [hb] at e
    simpa [zero, TLink.inst, pairInst, Ex.eval] using e.symm
  · next hm =>
    obtain ⟨i, hi, hlo, hhi⟩ := covered n starts h0 hs q hq
    have hne : st starts i ≠ q := by
      intro he
      apply hm
      rw [← he, st, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    have m : Item.link (chain.inst ps [i]) ∈ (links.piece ps).items := by
      simp only [Tmpl.piece, links, Many.eval]
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by rw [hlen]; exact hi), ?_⟩)
      have hc : (Ex.lt (startE + 1) nextE).eval ps [i] ≠ 0 := by
        have e1 : (startE + 1).eval ps [i] = st starts i + 1 := congrArg (· + 1) (start_eval n out starts i [])
        have e2 : nextE.eval ps [i] = nxt n starts i := next_eval n out starts i []
        have hl : (startE + 1).eval ps [i] < nextE.eval ps [i] := by rw [e1, e2]; omega
        change (if (startE + 1).eval ps [i] < nextE.eval ps [i] then 1 else 0) ≠ 0
        rw [ite_eq_left hl]
        exact Nat.one_ne_zero
      rw [ite_eq_right hc]
      exact List.mem_singleton.2 rfl
    have hcount : (chain.inst ps [i]).count = nxt n starts i - st starts i - 1 := by
      change nextE.eval ps [i] - startE.eval ps [i] - 1 = _
      rw [start_eval, next_eval]
    have e := h _ (link_mem m) (q - st starts i - 1) (by rw [hcount]; omega) _
      (mem_range_one pairInst ps [i] 8 (17 + .var 0, 17 + .var 0) j hj)
    have hsb : (chain.inst ps [i]).srcBase = out + 32 * st starts i := by
      change (p 1).eval ps [i] + 32 * startE.eval ps [i] = _
      rw [start_eval]
      rfl
    have hdb : (chain.inst ps [i]).dstBase = 32 * (st starts i + 1) := by
      change 32 * (startE.eval ps [i] + 1) = _
      rw [start_eval]
    rw [hsb, hdb] at e
    have e' : seg 0 (out + 32 * st starts i + (q - st starts i - 1) * 32 + (17 + j)) =
        seg 0 (32 * (st starts i + 1) + (q - st starts i - 1) * 32 + (17 + j)) := e
    rw [show 32 * q + (17 + j) = 32 * (st starts i + 1) + (q - st starts i - 1) * 32 + (17 + j) by omega, ← e']
    congr 1
    omega

/-! ## Calls -/

/-- The padding of a call with `k` message words: `0x30` in word `k`, `0x80` in the top byte of word 16. -/
def padWord (k i : Nat) : UInt64 := (if i = k then 0x30 else 0) ^^^ (if i = 16 then 0x8000000000000000 else 0)

/-- The input of a call: `k` message words and the padding xored into the state. -/
def block (s : List UInt64) (msg : Nat → UInt64) (k : Nat) : List UInt64 :=
  (List.range 25).map fun i => s.getD i 0 ^^^ (if i < k then msg i else 0) ^^^ padWord k i

/-- What the transcript identity states of the rate words: input xor previous output is the padded message block. -/
def Absorbs (w : Seg) (n out : Nat) (starts : List Nat) (len : Nat → Nat) (msg : Nat → Nat → UInt64) : Prop :=
  ∀ q < n, ∀ i < 17, w (32 * q + i) ^^^ (if q ∈ starts then 0 else w (out + 32 * (q - 1) + i)) =
    (if i < len q then msg q i else 0) ^^^ padWord (len q) i

/-- The state a call starts from. -/
def before (w : Seg) (out : Nat) (starts : List Nat) (q : Nat) : List UInt64 :=
  if q ∈ starts then List.replicate 25 0 else state25 w (out + 32 * (q - 1))

theorem state25_getD (w : Seg) (at' i : Nat) (hi : i < 25) : (state25 w at').getD i 0 = w (at' + i) := by
  simp [state25, List.getD_eq_getElem?_getD, hi]

theorem before_getD (w : Seg) (out : Nat) (starts : List Nat) (q i : Nat) (hi : i < 25) :
    (before w out starts q).getD i 0 = if q ∈ starts then 0 else w (out + 32 * (q - 1) + i) := by
  unfold before
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hi]; rfl
  · exact state25_getD w _ i hi

/-- **Every call of the tape is a duplex call.** `hp` is the Keccak coprocessor on the segment, `h25` its zero words. -/
theorem calls_sound (perm : List UInt64 → List UInt64) (n out : Nat) (starts : List Nat) (len : Nat → Nat)
    (msg : Nat → Nat → UInt64) (h0 : st starts 0 = 0) (hs : 0 < starts.length)
    (h : (links.piece (params n out starts)).Linked seg)
    (hp : ({ seg := 0, src := 0, dst := out, stride := 5, count := n } : Perm).Holds perm (seg 0)) (h25 : seg 0 25 = 0)
    (ha : Absorbs (seg 0) n out starts len msg) (hk : ∀ q < n, len q ≤ 16) (q : Nat) (hq : q < n) :
    state25 (seg 0) (out + 32 * q) = perm (block (before (seg 0) out starts q) (msg q) (len q)) := by
  have hperm : state25 (seg 0) (out + 32 * q) = perm (state25 (seg 0) (32 * q)) := by
    have := hp q hq
    simpa [Nat.mul_comm] using this
  rw [hperm]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' : i < 25 := List.mem_range.1 hi
  rw [before_getD _ _ _ _ _ hi']
  by_cases h17 : i < 17
  · have e := ha q hq i h17
    rw [UInt64.xor_assoc, ← e, ← UInt64.xor_assoc, UInt64.xor_comm _ (seg 0 (32 * q + i)), UInt64.xor_assoc,
      UInt64.xor_self, UInt64.xor_zero]
  · obtain ⟨j, rfl⟩ : ∃ j, i = 17 + j := ⟨i - 17, by omega⟩
    have hkq := hk q hq
    rw [capacity n out starts h0 hs h q hq j (by omega), h25, padWord, ite_eq_right (show ¬17 + j < len q by omega),
      ite_eq_right (show ¬17 + j = len q by omega), ite_eq_right (show ¬17 + j = 16 by omega)]
    simp

/-- The 25 linked words are the state after `prior` calls. -/
theorem state_sound (out prior dst : Nat) (h : (state.piece [out, prior, dst]).Linked seg) :
    state25 (seg 1) dst = state25 (seg 0) (out + 32 * (prior - 1)) := by
  apply List.map_congr_left
  intro j hj
  have e := h _ (link_mem (List.mem_singleton.2 rfl)) 0 (Nat.zero_lt_succ 0) _
    (mem_range_one pairInst [out, prior, dst] [] 25 (.var 0, .var 0) j (List.mem_range.1 hj))
  simpa [stateLink, TLink.inst, pairInst, p, Ex.eval] using e.symm

/-- The masked bits of the grinding draw are zero. -/
theorem work_sound (ops : Nat → UInt64 → UInt64) (hid : ∀ v, ops 0 v = v) (at' mask : Nat)
    (h : (work.piece [at', mask]).WordsHold ops seg) : seg 0 at' &&& UInt64.ofNat mask = 0 := by
  have e := h _ (word_mem (List.mem_singleton.2 rfl)) _ (List.mem_singleton.2 rfl) (at' / 32)
    (Nat.le_refl _) (Nat.lt_succ_self _)
  have hd : at' / 32 * 32 + at' % 32 = at' := by omega
  simpa [workRegion, TWRegion.inst, TWRow.inst, TWLin.inst, TWTerm.inst, WLin.eval, WRow.crossVal, Many.eval, TLane.inst,
    LaneRef.resolve, Ex.eval, p, hid, hd] using e

end sound

#assert_std_axioms capacity calls_sound state_sound work_sound

end Dsig.Sheetpan.Tape
