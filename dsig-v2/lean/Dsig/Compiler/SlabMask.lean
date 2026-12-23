import Dsig.Compiler.SlabCircuit
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabMask` — masks and compositions of linear-form terms

Every term operation of a linear form copies into each bit of its result one bit of its word or
zero (`SlabShiftOp.src`, `SlabShiftOp.getLsbD_eval`). An AND with a constant, a zero or sign
extension, and a shift of a shifted term are such selections too, so a lowering need not commit a
word for them: it asks for one operation that makes the same selection (`SlabShiftOp.fit?`), and
`SlabShiftOp.rsm` (rotate, shift arithmetically, mask by a periodic run) is that operation whenever
the selection is a rotation or signed field and its mask a run.

* `MaskCode.ofBits? v`: the run code of the word `v`, if it is one (`ofBits?_bits`).
* `SlabShiftOp.fit? f`: an `rsm` whose selection is `f` on bits `0 .. 63` (`fit?_src`).
* `SlabShiftOp.andConst? op c`: `op` followed by an AND with `c`, as one operation or as the zero
  term (`andConst?_eval`); `SlabLin.andConst? l c`: the form `l ∧ c` (`SlabLin.andConst?_eval`).
* `SlabShiftOp.after? outer inner`: `outer ∘ inner` as one operation (`after?_eval`);
  `SlabLin.shift? op l`: the form `op l` (`SlabLin.shift?_eval`).

Each returns `none` when the selection has no single operation; the lowering then commits a word
and an AND row as before.
-/

namespace Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## The run code of a word -/

/-- The run code with block length `2 ^ k` that `v` would have, if it has one: the run's length is
the number of ones in the first block and its start the bit after the first `0 → 1` step,
cyclically. -/
def MaskCode.candidate (v : BitVec 64) (k : Fin 7) : Option MaskCode :=
  let p := 2 ^ k.val
  let len := ((List.range p).filter fun t => v.getLsbD t).length
  if len = 0 then none
  else
    let st := ((List.range p).find? fun t => v.getLsbD t && !v.getLsbD ((t + p - 1) % p)).getD 0
    let c : MaskCode := ⟨k, ⟨st % 64, Nat.mod_lt _ (by omega)⟩, ⟨(len - 1) % 64, Nat.mod_lt _ (by omega)⟩⟩
    if c.bits = v ∧ c.WF then some c else none

/-- The run code of `v`, with the shortest block. -/
def MaskCode.ofBits? (v : BitVec 64) : Option MaskCode :=
  (List.finRange 7).findSome? (MaskCode.candidate v)

theorem MaskCode.ofBits?_bits {v : BitVec 64} {c : MaskCode} (h : MaskCode.ofBits? v = some c) :
    c.bits = v ∧ c.WF := by
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  unfold MaskCode.candidate at hk
  simp only at hk
  split at hk
  · cases hk
  · split at hk
    · cases hk; assumption
    · cases hk

/-! ## One operation for a selection -/

/-- `op.src` and `f` agree on bits `0 .. 63`, as a check. -/
def SlabShiftOp.agrees (op : SlabShiftOp) (f : Nat → Option Nat) : Bool :=
  (List.range 64).all fun i => op.src i == f i

theorem SlabShiftOp.agrees_src {op : SlabShiftOp} {f : Nat → Option Nat} (h : op.agrees f = true)
    (i : Nat) (hi : i < 64) : op.src i = f i := by
  unfold SlabShiftOp.agrees at h
  rw [List.all_eq_true] at h
  exact eq_of_beq (h i (List.mem_range.mpr hi))

/-- The mask of a selection: the bits it does not zero. -/
def selMask (f : Nat → Option Nat) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map fun i => (f i).isSome)).cast (by simp)

/-- An `rsm` whose selection is `f` on bits `0 .. 63`: its mask is `f`'s, its arithmetic shift the
first that fits (`0` first) and its rotation read off the lowest selected bit. -/
def SlabShiftOp.fit? (f : Nat → Option Nat) : Option SlabShiftOp :=
  match MaskCode.ofBits? (selMask f), (List.range 64).find? (fun i => (f i).isSome) with
  | some m, some i0 =>
    match f i0 with
    | some s0 =>
      (List.finRange 64).findSome? fun a =>
        let op := SlabShiftOp.rsm ⟨(s0 + 64 - min (i0 + a.val) 63) % 64, Nat.mod_lt _ (by omega)⟩ a m
        if op.agrees f then some op else none
    | none => none
  | _, _ => none

theorem SlabShiftOp.fit?_src {f : Nat → Option Nat} {op : SlabShiftOp} (h : SlabShiftOp.fit? f = some op)
    (i : Nat) (hi : i < 64) : op.src i = f i := by
  unfold SlabShiftOp.fit? at h
  split at h
  · split at h
    · obtain ⟨a, -, ha⟩ := List.exists_of_findSome?_eq_some h
      simp only at ha
      split at ha
      · cases ha; exact SlabShiftOp.agrees_src (by assumption) i hi
      · cases ha
    · cases h
  · cases h

/-- A selection `f` that `op` makes on bits `0 .. 63` decides `op.eval`. -/
theorem SlabShiftOp.eval_of_src {op : SlabShiftOp} {f : Nat → Option Nat}
    (h : ∀ i, i < 64 → op.src i = f i) (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (op.eval x).getLsbD i = (f i).elim false x.getLsbD := by
  rw [op.getLsbD_eval x i hi, h i hi]

/-! ## AND with a constant -/

/-- The selection of `op` followed by an AND with `c`. -/
def SlabShiftOp.andSrc (op : SlabShiftOp) (c : BitVec 64) (i : Nat) : Option Nat :=
  if c.getLsbD i then op.src i else none

/-- `op` followed by an AND with `c`: `some none` when every selected bit is cleared (the term is
zero), `some (some op')` with one operation `op'`, or `none`. -/
def SlabShiftOp.andConst? (op : SlabShiftOp) (c : BitVec 64) : Option (Option SlabShiftOp) :=
  if (List.range 64).all (fun i => (op.andSrc c i).isNone) then some none
  else (SlabShiftOp.fit? (op.andSrc c)).map some

theorem SlabShiftOp.andConst?_eval {op : SlabShiftOp} {c : BitVec 64} {r : Option SlabShiftOp}
    (h : op.andConst? c = some r) (x : BitVec 64) :
    r.elim 0#64 (·.eval x) = op.eval x &&& c := by
  unfold SlabShiftOp.andConst? at h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, op.getLsbD_eval x i hi]
  split at h
  · cases h
    rename_i hz
    rw [List.all_eq_true] at hz
    have := hz i (List.mem_range.mpr hi)
    simp only [SlabShiftOp.andSrc, Option.isNone_iff_eq_none] at this
    simp only [Option.elim, BitVec.getLsbD_zero]
    by_cases hc : c.getLsbD i
    · simp only [hc, ↓reduceIte] at this; rw [this]; rfl
    · simp [hc]
  · obtain ⟨op', h', rfl⟩ := Option.map_eq_some_iff.mp h
    show (op'.eval x).getLsbD i = _
    rw [SlabShiftOp.eval_of_src (SlabShiftOp.fit?_src h') x i hi, SlabShiftOp.andSrc]
    cases hs : op.src i <;> by_cases hc : c.getLsbD i <;> simp [hc, Option.elim]

/-! ## Composition -/

/-- The selection of `outer ∘ inner`. -/
def SlabShiftOp.afterSrc (outer inner : SlabShiftOp) (i : Nat) : Option Nat :=
  (outer.src i).bind inner.src

/-- `outer ∘ inner` as one operation. -/
def SlabShiftOp.after? (outer inner : SlabShiftOp) : Option SlabShiftOp :=
  SlabShiftOp.fit? (outer.afterSrc inner)

theorem SlabShiftOp.after?_eval {outer inner op : SlabShiftOp} (h : outer.after? inner = some op)
    (x : BitVec 64) : op.eval x = outer.eval (inner.eval x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [SlabShiftOp.eval_of_src (SlabShiftOp.fit?_src h) x i hi, outer.getLsbD_eval _ i hi]
  unfold SlabShiftOp.afterSrc
  cases hs : outer.src i with
  | none => rfl
  | some j =>
    show (inner.src j).elim false x.getLsbD = (inner.eval x).getLsbD j
    rw [inner.getLsbD_eval x j (outer.src_lt i hi j hs)]

/-! ## Linear forms -/

theorem foldl_xor_init (ts : List (Nat × SlabShiftOp)) (w : Nat → BitVec 64) (a : BitVec 64) :
    ts.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) a =
      a ^^^ ts.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) 0#64 := by
  induction ts generalizing a with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons]
    rw [ih (a ^^^ _), ih (0#64 ^^^ _)]
    simp [BitVec.xor_assoc]

theorem xor_and_right (a b c : BitVec 64) : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem SlabLin.eval_cons (c : BitVec 64) (t : Nat × SlabShiftOp) (ts : List (Nat × SlabShiftOp))
    (w : Nat → BitVec 64) :
    SlabLin.eval ⟨c, t :: ts⟩ w = t.2.eval (w t.1) ^^^ SlabLin.eval ⟨c, ts⟩ w := by
  simp only [SlabLin.eval, List.foldl_cons]
  rw [foldl_xor_init _ _ (c ^^^ _), foldl_xor_init _ _ c]
  rw [BitVec.xor_comm c, BitVec.xor_assoc]

/-- The terms of `l ∧ c`, each term's operation followed by the AND (zero terms dropped). -/
def andTerms? (c : BitVec 64) : List (Nat × SlabShiftOp) → Option (List (Nat × SlabShiftOp))
  | [] => some []
  | t :: ts => do
    let r ← t.2.andConst? c
    let rest ← andTerms? c ts
    pure (match r with | some op => (t.1, op) :: rest | none => rest)

/-- The form `l ∧ c`, when each term's operation followed by the AND is one operation. -/
def SlabLin.andConst? (l : SlabLin) (c : BitVec 64) : Option SlabLin :=
  (andTerms? c l.terms).map fun ts => ⟨l.constWord &&& c, ts⟩

theorem andTerms?_eval {c : BitVec 64} (k : BitVec 64) :
    ∀ {ts ts' : List (Nat × SlabShiftOp)}, andTerms? c ts = some ts' →
    ∀ w : Nat → BitVec 64, SlabLin.eval ⟨k &&& c, ts'⟩ w = SlabLin.eval ⟨k, ts⟩ w &&& c
  | [], ts', h, w => by
    simp only [andTerms?, Option.some.injEq] at h
    subst h
    rfl
  | t :: ts, ts', h, w => by
    simp only [andTerms?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, hr, rest, hrest, rfl⟩ := h
    have he := SlabShiftOp.andConst?_eval hr (w t.1)
    rw [SlabLin.eval_cons, xor_and_right, ← andTerms?_eval k hrest w]
    cases r with
    | none =>
      simp only [Option.elim] at he
      show SlabLin.eval ⟨k &&& c, rest⟩ w = _
      rw [← he, BitVec.zero_xor]
    | some op =>
      simp only [Option.elim] at he
      show SlabLin.eval ⟨k &&& c, (t.1, op) :: rest⟩ w = _
      rw [SlabLin.eval_cons, he]

theorem SlabLin.andConst?_eval {l l' : SlabLin} {c : BitVec 64} (h : l.andConst? c = some l')
    (w : Nat → BitVec 64) : l'.eval w = l.eval w &&& c := by
  obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
  exact andTerms?_eval l.constWord hts w

/-- The terms of `op l`, each composed with `op`. -/
def shiftTerms? (op : SlabShiftOp) : List (Nat × SlabShiftOp) → Option (List (Nat × SlabShiftOp))
  | [] => some []
  | t :: ts => do
    let o ← op.after? t.2
    let rest ← shiftTerms? op ts
    pure ((t.1, o) :: rest)

/-- The form `op l`, when `op` after each term's operation is one operation. -/
def SlabLin.shift? (op : SlabShiftOp) (l : SlabLin) : Option SlabLin :=
  (shiftTerms? op l.terms).map fun ts => ⟨op.eval l.constWord, ts⟩

theorem shiftTerms?_eval {op : SlabShiftOp} (k : BitVec 64) :
    ∀ {ts ts' : List (Nat × SlabShiftOp)}, shiftTerms? op ts = some ts' →
    ∀ w : Nat → BitVec 64, SlabLin.eval ⟨op.eval k, ts'⟩ w = op.eval (SlabLin.eval ⟨k, ts⟩ w)
  | [], ts', h, w => by
    simp only [shiftTerms?, Option.some.injEq] at h
    subst h
    rfl
  | t :: ts, ts', h, w => by
    simp only [shiftTerms?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨o, ho, rest, hrest, rfl⟩ := h
    rw [SlabLin.eval_cons, SlabLin.eval_cons, SlabShiftOp.eval_xor, shiftTerms?_eval k hrest w,
      SlabShiftOp.after?_eval ho]

theorem SlabLin.shift?_eval {op : SlabShiftOp} {l l' : SlabLin} (h : l.shift? op = some l')
    (w : Nat → BitVec 64) : l'.eval w = op.eval (l.eval w) := by
  obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
  exact shiftTerms?_eval l.constWord hts w

/-! ## The words a result reads -/

theorem andTerms?_fst {c : BitVec 64} :
    ∀ {ts ts' : List (Nat × SlabShiftOp)}, andTerms? c ts = some ts' →
    ∀ t ∈ ts', ∃ t0 ∈ ts, t0.1 = t.1
  | [], ts', h, t, ht => by
    simp only [andTerms?, Option.some.injEq] at h; subst h; cases ht
  | t0 :: ts, ts', h, t, ht => by
    simp only [andTerms?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, -, rest, hrest, rfl⟩ := h
    have ih := andTerms?_fst hrest
    cases r with
    | none =>
      obtain ⟨u, hu, he⟩ := ih t ht
      exact ⟨u, List.mem_cons_of_mem _ hu, he⟩
    | some op =>
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨t0, List.mem_cons_self .., rfl⟩
      · obtain ⟨u, hu, he⟩ := ih t ht
        exact ⟨u, List.mem_cons_of_mem _ hu, he⟩

/-- `l ∧ c` reads only words `l` reads. -/
theorem SlabLin.andConst?_terms {l l' : SlabLin} {c : BitVec 64} (h : l.andConst? c = some l') :
    ∀ t ∈ l'.terms, ∃ t0 ∈ l.terms, t0.1 = t.1 := by
  obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
  exact andTerms?_fst hts

theorem shiftTerms?_fst {op : SlabShiftOp} :
    ∀ {ts ts' : List (Nat × SlabShiftOp)}, shiftTerms? op ts = some ts' →
    ∀ t ∈ ts', ∃ t0 ∈ ts, t0.1 = t.1
  | [], ts', h, t, ht => by
    simp only [shiftTerms?, Option.some.injEq] at h; subst h; cases ht
  | t0 :: ts, ts', h, t, ht => by
    simp only [shiftTerms?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨o, -, rest, hrest, rfl⟩ := h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨t0, List.mem_cons_self .., rfl⟩
    · obtain ⟨u, hu, he⟩ := shiftTerms?_fst hrest t ht
      exact ⟨u, List.mem_cons_of_mem _ hu, he⟩

/-- `op l` reads only words `l` reads. -/
theorem SlabLin.shift?_terms {op : SlabShiftOp} {l l' : SlabLin} (h : l.shift? op = some l') :
    ∀ t ∈ l'.terms, ∃ t0 ∈ l.terms, t0.1 = t.1 := by
  obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
  exact shiftTerms?_fst hts

/-! ## Named operations -/

/-- The sign extension of the low half: rotate by 32, shift arithmetically by 32. -/
def SlabShiftOp.sext32 : SlabShiftOp := .rsm 32 32 ⟨0, 0, 0⟩

theorem SlabShiftOp.sext32_eval (x : BitVec 64) :
    SlabShiftOp.sext32.eval x = (x.setWidth 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [SlabShiftOp.getLsbD_eval _ _ _ hi, BitVec.getLsbD_signExtend]
  simp only [SlabShiftOp.sext32, SlabShiftOp.src, MaskCode.bit, MaskCode.period,
    show ((32 : Fin 64) : Nat) = 32 from rfl]
  by_cases h : i < 32
  · simp [h, hi, Nat.mod_one, show min (i + 32) 63 = i + 32 by omega,
      show (i + 32 + 32) % 64 = i by omega, Option.elim]
  · simp [h, hi, Nat.mod_one, show min (i + 32) 63 = 63 by omega,
      Option.elim, BitVec.msb_eq_getLsbD_last]

/-! ## Named masks -/

/-- Zero extension of the low half: bits `0 .. 31`. -/
def MaskCode.low32 : MaskCode := ⟨6, 0, 31⟩

#guard MaskCode.low32.bits == 0xFFFFFFFF#64
#guard MaskCode.ofBits? 0xFFFFFFFF#64 == some MaskCode.low32
#guard MaskCode.ofBits? 0x5555555555555555#64 == some ⟨1, 0, 0⟩
#guard MaskCode.ofBits? 0xFFEFFFFFFFFFFFFF#64 == some ⟨6, 53, 62⟩
#guard MaskCode.ofBits? lane16Mask == some ⟨4, 0, 14⟩
#guard MaskCode.ofBits? 0x3333#64 == none
/- Sign extension of the low half is one operation: rotate by 32, shift arithmetically by 32. -/
#guard SlabShiftOp.fit? (fun i => if i < 64 then some (min i 31) else none) == some (.rsm 32 32 ⟨0, 0, 0⟩)
/- A shift left by 3, then zero extension: one operation. -/
#guard (SlabShiftOp.sll 3).andConst? 0xFFFFFFFF#64 == some (some (.rsm 61 0 ⟨6, 3, 28⟩))
/- A 16-bit lane shift, then zero extension, selects two lanes only: no run, so no one operation. -/
#guard (SlabShiftOp.sll16 1).andConst? 0xFFFFFFFF#64 == none
/- The bytes 1 of a word, as `(x >> 8) & 0xFF` and as one operation. -/
#guard ((SlabShiftOp.srl 8).andConst? 0xFF#64).map (·.map fun op => op.eval 0x1122334455667788#64) ==
  some (some 0x77#64)

#assert_std_axioms MaskCode.ofBits?_bits SlabShiftOp.fit?_src SlabShiftOp.eval_of_src
  SlabShiftOp.andConst?_eval SlabShiftOp.after?_eval SlabLin.andConst?_eval SlabLin.shift?_eval
  SlabLin.andConst?_terms SlabLin.shift?_terms SlabShiftOp.sext32_eval

end Dsig.Compiler.SlabCircuit
