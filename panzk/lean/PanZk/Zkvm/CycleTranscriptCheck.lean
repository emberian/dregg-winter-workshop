-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.KeyWeight
import PanZk.Zkvm.CycleTape

/-! # What a key's transcript check states of its tape

A cycle key's unified argument checks one identity over its Keccak segment, `TranscriptCheckSpec` (`transcript_tape.rs`;
its two sides are `KeyWeight.trWeight` and `KeyWeight.trTarget`, equal to Rust's by `KeyWeightCMain.compiled_eq`). Both
sides are sums of monomials: stream offset `o` stands for `mono o` (`zeta^o`, with the lifted call's independent ladders),
and word 16 of call `p` for `eta · mono (16 p)`. A table on which the identity holds as a polynomial has, monomial by
monomial:

* at `mono (16 p + w)`, `w < 16`: word `w` of call `p`'s input, xor word `w` of call `p - 1`'s output when `p` does not
  start a duplex, is the xor of the words the spec's spans, constant table and constant runs put at offset `16 p + w`
  (`streamAt`), xor `0x30` where a padding run ends a block of fewer than 16 words (`padStream`);
* at `eta · mono (16 p)`: the same sum at word 16 is `0x80 << 56`, xor `0x30` where call `p` takes 16 words (`padEta`).

`Coeffs` is that reading, stated over the key's own `Transcript` and table. It is what the unified argument's acceptance
gives (as `Piece.Linked` is for links), not proved here. `wf` is what Rust's `compile_recorded` checks before it writes the
spec, as a function a key can be evaluated on: each call is covered by one padding run, with at most 16 words, and every
source sits in the first `k` words of its call's block. `absorbs`: with both, the key's tape satisfies `Tape.Absorbs` at
the spec's call lengths and with the stream words as messages, and `CycleTape.Holds` follows from the pieces (`holds`).
`wf` also says that no two sources share a stream offset (the builder's "overlapping prefix absorb spans"), so the stream
word at a source's offset is that source's word alone: a witness span's table word (`streamAt_span`), a constant run's
constant (`streamAt_const`). -/
namespace PanZk.Zkvm.CycleTranscriptCheck

open PanZk.Zkvm.KeyWeight (Layout Transcript WitnessSpan ConstTable ConstEntry PadRun domainDuplex padTop)
set_option autoImplicit false

/-- The xor of a list of words. -/
def xorAll (ws : List UInt64) : UInt64 := ws.foldr (· ^^^ ·) 0

theorem xorAll_nil : xorAll [] = 0 := rfl

/-! ## The two sides at one monomial -/

/-- The table word that word `j` of lane `i` of a witness span reads (`trWeight`'s `address`). -/
def spanWord (L : Layout) (s : WitnessSpan) (i j : Nat) : Nat :=
  if s.slots then L.wordStart s.seg + s.base + i * s.stride + j / 5 * 8 + j % 5
  else L.wordStart s.seg + s.base + i * s.stride + j

/-- The words a witness span puts at stream offset `o`. -/
def spanAt (L : Layout) (tbl : Nat → UInt64) (s : WitnessSpan) (o : Nat) : List UInt64 :=
  (List.range s.count).flatMap fun i => (List.range s.words).filterMap fun j =>
    if s.offset + i * s.streamStride + j = o then some (tbl (spanWord L s i j)) else none

/-- The words a constant table puts at stream offset `o`. -/
def tableAt (L : Layout) (tbl : Nat → UInt64) (tab : ConstTable) (o : Nat) : List UInt64 :=
  tab.entries.flatMap fun e => (List.range e.wordLen).flatMap fun j =>
    e.occurrences.flatMap fun (start, stride, count) => (List.range count).filterMap fun i =>
      if start + i * stride + j = o then some (tbl (L.wordStart tab.seg + tab.base + e.wordOffset + j)) else none

/-- The words the constant runs put at stream offset `o` (`trTarget`'s `value`). -/
def constAt (t : Transcript) (o : Nat) : List UInt64 :=
  t.constRuns.flatMap fun (b, ws) => ws.zipIdx.filterMap fun (x, j) => if b + j = o then some x else none

/-- Everything the spec absorbs at stream offset `o`. -/
def streamAt (L : Layout) (t : Transcript) (tbl : Nat → UInt64) (o : Nat) : UInt64 :=
  xorAll (t.spans.flatMap fun s => spanAt L tbl s o) ^^^
    xorAll (match t.table with | none => [] | some tab => tableAt L tbl tab o) ^^^ xorAll (constAt t o)

/-- The calls a padding run names, each with its block length. -/
def runCalls (r : PadRun) : List (Nat × Nat) := (List.range r.count).map fun i => (r.pStart + i * r.pStride, r.kWords)

/-- The padding the spec puts at stream offset `o`: `0x30` after each block of fewer than 16 words (`trTarget`'s
`domain` at `mono`). -/
def padStream (t : Transcript) (o : Nat) : UInt64 :=
  xorAll ((t.padRuns.flatMap runCalls).filterMap fun (c, k) => if k ≠ 16 ∧ 16 * c + k = o then some domainDuplex else none)

/-- The padding at word 16 of call `p`: the top bit, and `0x30` when the call takes 16 words (`trTarget`'s `top` and
`domain` at `eta`). -/
def padEta (t : Transcript) (p : Nat) : UInt64 :=
  padTop ^^^ xorAll ((t.padRuns.flatMap runCalls).filterMap fun (c, k) => if k = 16 ∧ c = p then some domainDuplex else none)

/-- The first word of the Keccak segment, and the first word of its outputs. -/
def k0 (L : Layout) (t : Transcript) : Nat := L.wordStart t.keccakSeg
def half (L : Layout) (t : Transcript) : Nat := 2 ^ (L.seg t.keccakSeg).vars / 64 / 2

/-- **The transcript identity, monomial by monomial**, on the table `tbl`. -/
def Coeffs (L : Layout) (t : Transcript) (tbl : Nat → UInt64) : Prop :=
  ∀ p < t.tCalls,
    (∀ w < 16, tbl (k0 L t + 32 * p + w) ^^^ (if t.fresh p then 0 else tbl (k0 L t + half L t + 32 * (p - 1) + w)) =
      streamAt L t tbl (16 * p + w) ^^^ padStream t (16 * p + w)) ∧
    tbl (k0 L t + 32 * p + 16) ^^^ (if t.fresh p then 0 else tbl (k0 L t + half L t + 32 * (p - 1) + 16)) = padEta t p

/-! ## What the spec's builder checks -/

/-- The block lengths the padding runs give call `p`. -/
def hits (t : Transcript) (p : Nat) : List Nat := (t.padRuns.flatMap runCalls).filterMap fun (c, k) => if c = p then some k else none

/-- Call `p`'s block length. -/
def kOf (t : Transcript) (p : Nat) : Nat := (hits t p).headD 0

/-- The stream offsets the spec's sources occupy. -/
def sourceOffsets (t : Transcript) : List Nat :=
  (t.spans.flatMap fun s => (List.range s.count).flatMap fun i => (List.range s.words).map fun j =>
      s.offset + i * s.streamStride + j) ++
    (match t.table with
      | none => []
      | some tab => tab.entries.flatMap fun e => (List.range e.wordLen).flatMap fun j =>
          e.occurrences.flatMap fun (start, stride, count) => (List.range count).map fun i => start + i * stride + j) ++
    t.constRuns.flatMap fun (b, ws) => (List.range ws.length).map fun j => b + j

/-- **A well-formed spec**, as `compile_recorded` builds one: every call has one block length, of at most 16 words, every
padding run element of a call has at most 16, every source of an offset of a call lies in the first `k` words of its
block, and no two sources share an offset. -/
def wf (t : Transcript) : Bool :=
  ((List.range t.tCalls).all fun p => hits t p == [kOf t p] && kOf t p ≤ 16) &&
    ((t.padRuns.flatMap runCalls).all fun (c, k) => !(c < t.tCalls) || k ≤ 16) &&
    ((sourceOffsets t).all fun o => !(o < 16 * t.tCalls) || decide (o % 16 < kOf t (o / 16))) &&
    decide (sourceOffsets t).Nodup

/-! ## The tape -/

theorem fresh_iff (t : Transcript) (p : Nat) : t.fresh p = true ↔ p ∈ 0 :: t.restarts := by
  simp only [Transcript.fresh, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_cons]

theorem filterMap_congr' {α β : Type} (l : List α) (f g : α → Option β) (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem filterMap_nil {α β : Type} (l : List α) (f : α → Option β) (h : ∀ x ∈ l, f x = none) : l.filterMap f = [] :=
  List.filterMap_eq_nil_iff.2 h

/-- No source of the spec at offset `o`: nothing is absorbed there. -/
theorem streamAt_zero (L : Layout) (t : Transcript) (tbl : Nat → UInt64) (o : Nat) (h : o ∉ sourceOffsets t) :
    streamAt L t tbl o = 0 := by
  simp only [sourceOffsets, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, not_or, not_exists,
    not_and] at h
  obtain ⟨⟨hs, htab⟩, hc⟩ := h
  have e1 : (t.spans.flatMap fun s => spanAt L tbl s o) = [] := by
    refine List.flatMap_eq_nil_iff.2 fun s hs' => List.flatMap_eq_nil_iff.2 fun i hi => filterMap_nil _ _ fun j hj => ?_
    rw [if_neg]
    exact fun e => hs s hs' i (List.mem_range.1 hi) j (List.mem_range.1 hj) e
  have e2 : (match t.table with | none => [] | some tab => tableAt L tbl tab o) = [] := by
    cases ht : t.table with
    | none => rfl
    | some tab =>
      rw [ht] at htab
      simp only [List.mem_flatMap, List.mem_map, List.mem_range, not_exists, not_and] at htab
      refine List.flatMap_eq_nil_iff.2 fun e he => List.flatMap_eq_nil_iff.2 fun j hj =>
        List.flatMap_eq_nil_iff.2 fun oc hoc => ?_
      obtain ⟨start, stride, count⟩ := oc
      refine filterMap_nil _ _ fun i hi => ?_
      rw [if_neg]
      exact fun e' => htab e he j (List.mem_range.1 hj) (start, stride, count) hoc i (List.mem_range.1 hi) e'
  have e3 : constAt t o = [] := by
    refine List.flatMap_eq_nil_iff.2 fun bw hbw => ?_
    obtain ⟨b, ws⟩ := bw
    refine filterMap_nil _ _ fun xj hxj => ?_
    obtain ⟨x, j⟩ := xj
    dsimp only
    rw [if_neg]
    have hj : j < ws.length := by
      obtain ⟨-, h2, -⟩ := List.mem_zipIdx hxj
      omega
    exact fun e => hc (b, ws) hbw j hj e
  rw [streamAt, e1, e2, e3]
  rfl

section wf

variable {t : Transcript} (hw : wf t = true)
include hw

theorem wf_hits {p : Nat} (hp : p < t.tCalls) : hits t p = [kOf t p] ∧ kOf t p ≤ 16 := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at hw
  exact hw.1.1.1 p hp

theorem wf_small {c k : Nat} (hm : (c, k) ∈ t.padRuns.flatMap runCalls) (hc : c < t.tCalls) : k ≤ 16 := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true] at hw
  have := hw.1.1.2 (c, k) hm
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at this
  omega

theorem wf_sources {o : Nat} (hm : o ∈ sourceOffsets t) (ho : o < 16 * t.tCalls) : o % 16 < kOf t (o / 16) := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true] at hw
  have := hw.1.2 o hm
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at this
  omega

theorem wf_nodup : (sourceOffsets t).Nodup := by
  simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact hw.2

omit hw in
/-- The padding entries that match one call, against the call's own block length. -/
theorem pad_list {p : Nat} (P : Nat → Nat → Prop) [∀ c k, Decidable (P c k)]
    (hP : ∀ c k, (c, k) ∈ t.padRuns.flatMap runCalls → P c k → c = p) :
    (t.padRuns.flatMap runCalls).filterMap (fun (c, k) => if P c k then some domainDuplex else none) =
      (hits t p).filterMap fun k => if P p k then some domainDuplex else none := by
  unfold hits
  rw [List.filterMap_filterMap]
  apply filterMap_congr'
  intro ck hck
  obtain ⟨c, k⟩ := ck
  by_cases hc : c = p
  · subst hc; simp
  · have : ¬ P c k := fun h => hc (hP c k hck h)
    simp [hc, this]

theorem padStream_at {p w : Nat} (hp : p < t.tCalls) (hw16 : w < 16) :
    padStream t (16 * p + w) = if kOf t p ≠ 16 ∧ kOf t p = w then domainDuplex else 0 := by
  unfold padStream
  rw [pad_list (p := p) (fun c k => k ≠ 16 ∧ 16 * c + k = 16 * p + w) (fun c k hm ⟨h16, he⟩ => by
    have hs : c < t.tCalls → k ≤ 16 := wf_small hw hm
    by_cases hc : c < t.tCalls
    · have := hs hc; omega
    · omega), (wf_hits hw hp).1]
  by_cases h : kOf t p ≠ 16 ∧ kOf t p = w
  · obtain ⟨_, hk⟩ := h
    have hw' : w ≠ 16 := by omega
    rw [hk]
    simp [hw', xorAll]
  · have h' : ¬ (kOf t p ≠ 16 ∧ 16 * p + kOf t p = 16 * p + w) := fun ⟨a, b⟩ => h ⟨a, by omega⟩
    simp [h, h', xorAll]

theorem padEta_at {p : Nat} (hp : p < t.tCalls) :
    padEta t p = padTop ^^^ if kOf t p = 16 then domainDuplex else 0 := by
  unfold padEta
  rw [pad_list (p := p) (fun c k => k = 16 ∧ c = p) (fun _ _ _ h => h.2), (wf_hits hw hp).1]
  by_cases h : kOf t p = 16 <;> simp [h, xorAll]

end wf

/-- **The key's tape absorbs its stream.** On a table where the transcript identity holds monomial by monomial, a
well-formed spec's Keccak segment satisfies `Tape.Absorbs` with the spec's call count, its restarts, its block lengths and
the words its sources put at each offset as the messages. -/
theorem absorbs (L : Layout) (t : Transcript) (tbl : Nat → UInt64) (hc : Coeffs L t tbl) (hw : wf t = true) :
    Dsig.Sheetpan.Tape.Absorbs (fun i => tbl (k0 L t + i)) t.tCalls (half L t) (0 :: t.restarts) (kOf t)
      (fun p w => streamAt L t tbl (16 * p + w)) := by
  intro q hq i hi
  dsimp only
  obtain ⟨hlo, h16⟩ := hc q hq
  have hfr : (if q ∈ 0 :: t.restarts then (0 : UInt64) else tbl (k0 L t + (half L t + 32 * (q - 1) + i))) =
      if t.fresh q then 0 else tbl (k0 L t + half L t + 32 * (q - 1) + i) := by
    by_cases hf : t.fresh q = true
    · rw [if_pos ((fresh_iff t q).1 hf), if_pos hf]
    · rw [if_neg (fun hm => hf ((fresh_iff t q).2 hm)), if_neg hf]
      congr 1
      omega
  show tbl (k0 L t + (32 * q + i)) ^^^ _ = _
  rw [hfr, ← Nat.add_assoc]
  have hk := (wf_hits hw hq).2
  by_cases hi16 : i < 16
  · rw [hlo i hi16, padStream_at hw hq hi16, Dsig.Sheetpan.Tape.padWord, if_neg (show i ≠ 16 by omega)]
    by_cases hik : i < kOf t q
    · rw [if_pos hik, if_neg (show ¬ (kOf t q ≠ 16 ∧ kOf t q = i) by omega), if_neg (show i ≠ kOf t q by omega)]
      try simp only [UInt64.xor_zero]
    · have hz : streamAt L t tbl (16 * q + i) = 0 := by
        apply streamAt_zero
        intro hm
        have := wf_sources hw hm (by omega)
        rw [show (16 * q + i) % 16 = i by omega, show (16 * q + i) / 16 = q by omega] at this
        exact hik this
      rw [hz, if_neg hik]
      by_cases he : i = kOf t q
      · rw [if_pos ⟨by omega, he.symm⟩, if_pos he]
        try simp only [UInt64.xor_zero, domainDuplex]
      · rw [if_neg (fun h => he h.2.symm), if_neg he]
        try simp only [UInt64.xor_zero, domainDuplex]
  · have : i = 16 := by omega
    subst this
    rw [h16, padEta_at hw hq, Dsig.Sheetpan.Tape.padWord, if_neg (show ¬ 16 < kOf t q by omega), if_pos rfl]
    by_cases he : kOf t q = 16
    · rw [if_pos he, if_pos he.symm]
      simp only [padTop, domainDuplex]
      decide
    · rw [if_neg he, if_neg (Ne.symm he)]
      simp only [padTop]
      decide

/-- Every call of a well-formed spec takes at most 16 words. -/
theorem short (t : Transcript) (hw : wf t = true) : ∀ q < t.tCalls, kOf t q ≤ 16 := fun _ hq => (wf_hits hw hq).2

/-- **The tape's premises, from the key.** A table whose Keccak segment is the spec's (`hseg`), on which the transcript
identity holds monomial by monomial and the tape's links, permutation calls and zero word hold, satisfies
`CycleTape.Holds` at the spec's calls, restarts and block lengths, with the stream words as messages: what
`CycleTape.tape_draws` and `CycleTapeReplay.replay_draws` take. -/
theorem holds {seg : Nat → Dsig.Sheetpan.Seg} {perm : List UInt64 → List UInt64} (L : Layout) (t : Transcript)
    (tbl : Nat → UInt64) (hc : Coeffs L t tbl) (hw : wf t = true) (hseg : seg 0 = fun i => tbl (k0 L t + i))
    (hl : (Dsig.Sheetpan.Tape.links.piece (Dsig.Sheetpan.Tape.params t.tCalls (half L t) (0 :: t.restarts))).Linked seg)
    (hk : ({ seg := 0, src := 0, dst := half L t, stride := 5, count := t.tCalls } : Dsig.Sheetpan.Perm).Holds perm (seg 0))
    (h25 : seg 0 25 = 0) :
    CycleTape.Holds seg perm t.tCalls (half L t) (0 :: t.restarts) (kOf t) (fun p w => streamAt L t tbl (16 * p + w)) where
  first := rfl
  some := by simp
  links := hl
  keccak := hk
  origin := h25
  absorbs := by rw [hseg]; exact absorbs L t tbl hc hw
  short := short t hw

/-! ## A source's word

The sources as one list of words, each with its stream offset. Where the offsets are all different, the word a list
puts at an offset of one of its entries is that entry's word. -/

/-- The word an offset-tagged word puts at offset `o`: itself when it sits there. -/
def pick (o : Nat) (p : Nat × UInt64) : Option UInt64 := if p.1 = o then some p.2 else none

theorem xorAll_append (a b : List UInt64) : xorAll (a ++ b) = xorAll a ^^^ xorAll b := by
  induction a with
  | nil => exact UInt64.zero_xor.symm
  | cons x a ih =>
    show x ^^^ xorAll (a ++ b) = x ^^^ xorAll a ^^^ xorAll b
    rw [ih, UInt64.xor_assoc]

theorem flatMap_congr' {α β : Type} (l : List α) (f g : α → List β) (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- A list with no word at offset `o` puts nothing there. -/
theorem pick_nil (l : List (Nat × UInt64)) (o : Nat) (h : o ∉ l.map Prod.fst) : l.filterMap (pick o) = [] := by
  refine filterMap_nil _ _ fun p hp => ?_
  obtain ⟨a, x⟩ := p
  refine if_neg fun e => h (List.mem_map.2 ⟨(a, x), hp, e⟩)

/-- A list whose offsets are all different puts one word at the offset of each of its entries. -/
theorem pick_nodup (l : List (Nat × UInt64)) (hn : (l.map Prod.fst).Nodup) (o : Nat) (v : UInt64) (hm : (o, v) ∈ l) :
    l.filterMap (pick o) = [v] := by
  induction l with
  | nil => cases hm
  | cons p l ih =>
    obtain ⟨a, w⟩ := p
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨hna, hn⟩ := hn
    rcases List.mem_cons.1 hm with h | h
    · obtain ⟨ha, hv⟩ := Prod.mk.inj h
      subst ha hv
      rw [List.filterMap_cons_some (show pick o (o, v) = some v from if_pos rfl), pick_nil l o hna]
    · have hne : pick o (a, w) = none := by
        refine if_neg fun e => hna ?_
        rw [show (a, w).1 = o from e]
        exact List.mem_map.2 ⟨(o, v), h, rfl⟩
      rw [List.filterMap_cons_none hne]
      exact ih hn h

/-- **Where the offsets are all different, the xor of the words at an entry's offset is the entry's word.** -/
theorem xorAll_pick (l : List (Nat × UInt64)) (hn : (l.map Prod.fst).Nodup) (o : Nat) (v : UInt64) (hm : (o, v) ∈ l) :
    xorAll (l.filterMap (pick o)) = v := by
  rw [pick_nodup l hn o v hm]
  exact UInt64.xor_zero

/-- The words of a witness span, each with its stream offset. -/
def spanSources (L : Layout) (tbl : Nat → UInt64) (s : WitnessSpan) : List (Nat × UInt64) :=
  (List.range s.count).flatMap fun i => (List.range s.words).map fun j =>
    (s.offset + i * s.streamStride + j, tbl (spanWord L s i j))

/-- The words of a constant table, each with its stream offset. -/
def tableSources (L : Layout) (tbl : Nat → UInt64) (tab : ConstTable) : List (Nat × UInt64) :=
  tab.entries.flatMap fun e => (List.range e.wordLen).flatMap fun j =>
    e.occurrences.flatMap fun (start, stride, count) => (List.range count).map fun i =>
      (start + i * stride + j, tbl (L.wordStart tab.seg + tab.base + e.wordOffset + j))

/-- The words of the constant runs, each with its stream offset. -/
def constSources (t : Transcript) : List (Nat × UInt64) :=
  t.constRuns.flatMap fun (b, ws) => ws.zipIdx.map fun (x, j) => (b + j, x)

/-- Every word the spec absorbs, with its stream offset, in `sourceOffsets`' order. -/
def sources (L : Layout) (t : Transcript) (tbl : Nat → UInt64) : List (Nat × UInt64) :=
  (t.spans.flatMap fun s => spanSources L tbl s) ++
    (match t.table with | none => [] | some tab => tableSources L tbl tab) ++ constSources t

theorem spanSources_at (L : Layout) (tbl : Nat → UInt64) (s : WitnessSpan) (o : Nat) :
    (spanSources L tbl s).filterMap (pick o) = spanAt L tbl s o := by
  simp only [spanSources, spanAt, List.filterMap_flatMap, List.filterMap_map, Function.comp_def, pick]

theorem tableSources_at (L : Layout) (tbl : Nat → UInt64) (tab : ConstTable) (o : Nat) :
    (tableSources L tbl tab).filterMap (pick o) = tableAt L tbl tab o := by
  unfold tableSources tableAt
  rw [List.filterMap_flatMap]
  refine flatMap_congr' _ _ _ fun e _ => ?_
  rw [List.filterMap_flatMap]
  refine flatMap_congr' _ _ _ fun j _ => ?_
  rw [List.filterMap_flatMap]
  refine flatMap_congr' _ _ _ fun oc _ => ?_
  obtain ⟨start, stride, count⟩ := oc
  simp only [List.filterMap_map, Function.comp_def, pick]

theorem constSources_at (t : Transcript) (o : Nat) : (constSources t).filterMap (pick o) = constAt t o := by
  unfold constSources constAt
  rw [List.filterMap_flatMap]
  refine flatMap_congr' _ _ _ fun bw _ => ?_
  obtain ⟨b, ws⟩ := bw
  dsimp only
  rw [List.filterMap_map]
  refine filterMap_congr' _ _ _ fun xj _ => ?_
  obtain ⟨x, j⟩ := xj
  rfl

theorem sources_at (L : Layout) (t : Transcript) (tbl : Nat → UInt64) (o : Nat) :
    (sources L t tbl).filterMap (pick o) =
      (t.spans.flatMap fun s => spanAt L tbl s o) ++
        (match t.table with | none => [] | some tab => tableAt L tbl tab o) ++ constAt t o := by
  unfold sources
  simp only [List.filterMap_append, List.filterMap_flatMap, spanSources_at, constSources_at]
  cases t.table with
  | none => rfl
  | some tab => simp only [tableSources_at]

/-- The stream word at an offset is the xor of the sources' words there. -/
theorem streamAt_sources (L : Layout) (t : Transcript) (tbl : Nat → UInt64) (o : Nat) :
    streamAt L t tbl o = xorAll ((sources L t tbl).filterMap (pick o)) := by
  unfold streamAt
  rw [sources_at, xorAll_append, xorAll_append]

theorem spanSources_fst (L : Layout) (tbl : Nat → UInt64) (s : WitnessSpan) :
    (spanSources L tbl s).map Prod.fst =
      (List.range s.count).flatMap fun i => (List.range s.words).map fun j => s.offset + i * s.streamStride + j := by
  simp only [spanSources, List.map_flatMap, List.map_map, Function.comp_def]

theorem tableSources_fst (L : Layout) (tbl : Nat → UInt64) (tab : ConstTable) :
    (tableSources L tbl tab).map Prod.fst =
      tab.entries.flatMap fun e => (List.range e.wordLen).flatMap fun j =>
        e.occurrences.flatMap fun (start, stride, count) => (List.range count).map fun i => start + i * stride + j := by
  unfold tableSources
  rw [List.map_flatMap]
  refine flatMap_congr' _ _ _ fun e _ => ?_
  rw [List.map_flatMap]
  refine flatMap_congr' _ _ _ fun j _ => ?_
  rw [List.map_flatMap]
  refine flatMap_congr' _ _ _ fun oc _ => ?_
  obtain ⟨start, stride, count⟩ := oc
  simp only [List.map_map, Function.comp_def]

theorem constSources_fst (t : Transcript) :
    (constSources t).map Prod.fst = t.constRuns.flatMap fun (b, ws) => (List.range ws.length).map fun j => b + j := by
  unfold constSources
  rw [List.map_flatMap]
  refine flatMap_congr' _ _ _ fun bw _ => ?_
  obtain ⟨b, ws⟩ := bw
  dsimp only
  have h : ws.zipIdx.map Prod.snd = List.range ws.length := by rw [List.zipIdx_map_snd, List.range_eq_range']
  rw [← h, List.map_map, List.map_map]
  refine List.map_congr_left fun xj _ => ?_
  obtain ⟨x, j⟩ := xj
  rfl

/-- The sources' offsets are the offsets `wf` reads. -/
theorem sources_fst (L : Layout) (t : Transcript) (tbl : Nat → UInt64) :
    (sources L t tbl).map Prod.fst = sourceOffsets t := by
  unfold sources sourceOffsets
  simp only [List.map_append, List.map_flatMap, spanSources_fst, constSources_fst]
  cases t.table with
  | none => rfl
  | some tab => simp only [tableSources_fst]

/-- A witness span's word is what the stream holds at its offset. -/
theorem streamAt_span (L : Layout) (t : Transcript) (tbl : Nat → UInt64) (hw : wf t = true)
    (s : WitnessSpan) (hs : s ∈ t.spans) (i j : Nat) (hi : i < s.count) (hj : j < s.words) :
    streamAt L t tbl (s.offset + i * s.streamStride + j) = tbl (spanWord L s i j) := by
  rw [streamAt_sources]
  refine xorAll_pick _ (by rw [sources_fst]; exact wf_nodup hw) _ _ ?_
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, ?_⟩))
  exact List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

/-- A constant run's word is what the stream holds at its offset. -/
theorem streamAt_const (L : Layout) (t : Transcript) (tbl : Nat → UInt64) (hw : wf t = true)
    (b : Nat) (ws : List UInt64) (hb : (b, ws) ∈ t.constRuns) (j : Nat) (hj : j < ws.length) :
    streamAt L t tbl (b + j) = ws.getD j 0 := by
  rw [streamAt_sources]
  refine xorAll_pick _ (by rw [sources_fst]; exact wf_nodup hw) _ _ ?_
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(b, ws), hb, ?_⟩)
  refine List.mem_map.2 ⟨(ws.getD j 0, j), ?_, rfl⟩
  rw [List.mk_mem_zipIdx_iff_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

/-! ## The premises have an instance

One call that absorbs nothing: the spec is well formed and a table meets its identity, so `absorbs` and `holds` apply to
something. These are examples, not theorems: a table of one's own choosing meets `Coeffs`, and at a real key `Coeffs` is
the unified argument's to give, which the statement audit should go on reporting. -/

def emptySpec : Transcript :=
  { keccakSeg := 0, tCalls := 1, padRuns := [⟨0, 0, 1, 0⟩], constRuns := [], table := none, spans := [], restarts := [] }

def emptyLayout : Layout := ⟨13, [⟨13, 0⟩]⟩

/-- Call 0's input: `0x30` in word 0 (a block of no words) and the top bit in word 16. -/
def emptyTable (i : Nat) : UInt64 := if i = 0 then domainDuplex else if i = 16 then padTop else 0

example : wf emptySpec = true := by decide

example : Coeffs emptyLayout emptySpec emptyTable := by
  unfold Coeffs
  decide

#assert_std_axioms streamAt_zero padStream_at padEta_at absorbs short holds streamAt_span streamAt_const

end PanZk.Zkvm.CycleTranscriptCheck
