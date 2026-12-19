import RvLift.Isa.MemLemmas
import RvLift.Arx.Lift

/-!
# Memory after a region's stores

The stores a region made are a list of records `Rec` (address, width, value), applied in order
(`storeMem`). Byte `x` of the memory after them is the byte of the newest record that covers `x`,
or the entry memory's (`storeMem_apply`). A load reads only its own bytes (`load_congr`), and a
load whose bytes are bytes `d, d+1, …` of a value `v` reads `v` shifted right by `d` bytes,
extended as the load says (`load_of_bytes`, `LOp.ext`). So a load whose bytes all lie in the
newest record that shares a byte with it reads that record's value (`load_storeMem_some`), and a
load that shares a byte with no record reads the entry memory (`load_storeMem_none`).
-/

namespace RvLift.Arx

open RvLift.Isa RvLift.Isa.Mem

theorem extract_setWidth {k : Nat} (x : Word) (s l : Nat) (h : s + l ≤ k) :
    (x.setWidth k).extractLsb' s l = x.extractLsb' s l := by
  ext i hi
  simp [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth]
  omega

theorem ite_byte (m : Mem) (x a v : Word) (k n : Nat) (hk : 8 * n ≤ k) :
    (if (x - a).toNat < n then (v.setWidth k).extractLsb' (8 * (x - a).toNat) 8 else m x) =
      if (x - a).toNat < n then byteOf v (x - a).toNat else m x := by
  by_cases h : (x - a).toNat < n
  · rw [if_pos h, if_pos h, byteOf, extract_setWidth]; omega
  · rw [if_neg h, if_neg h]

theorem store_apply (w : SWidth) (m : Mem) (a v x : Word) :
    w.store m a v x = if (x - a).toNat < w.bytes then byteOf v (x - a).toNat else m x := by
  cases w
  · show m.write8 a (v.setWidth 8) x = _; rw [write8_apply]; exact ite_byte m x a v 8 1 (by decide)
  · show m.write16 a (v.setWidth 16) x = _; rw [write16_apply]; exact ite_byte m x a v 16 2 (by decide)
  · show m.write32 a (v.setWidth 32) x = _; rw [write32_apply]; exact ite_byte m x a v 32 4 (by decide)
  · show m.write64 a v x = _; rw [write64_apply]; rfl

theorem byteOf_shift (v : Word) (d i : Nat) : byteOf (v >>> (8 * d)) i = byteOf v (d + i) := by
  unfold byteOf
  ext j hj
  rw [BitVec.getElem_extractLsb', BitVec.getElem_extractLsb', BitVec.getLsbD_ushiftRight]
  congr 1; omega

theorem read16_congr {m m' : Mem} {a : Word} (h0 : m a = m' a) (h1 : m (a + 1) = m' (a + 1)) :
    m.read16 a = m'.read16 a := by
  simp only [read16, h0, h1]

theorem read32_congr {m m' : Mem} {a : Word} (h : ∀ i < 4, m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) :
    m.read32 a = m'.read32 a := by
  have h0 : m a = m' a := by simpa using h 0 (by decide)
  have h1 : m (a + 1) = m' (a + 1) := h 1 (by decide)
  have h2 : m (a + 2) = m' (a + 2) := h 2 (by decide)
  have h3 : m (a + 2 + 1) = m' (a + 2 + 1) := by rw [BitVec.add_assoc]; exact h 3 (by decide)
  simp only [read32]
  rw [read16_congr h0 h1, read16_congr h2 h3]

theorem read64_congr {m m' : Mem} {a : Word} (h : ∀ i < 8, m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) :
    m.read64 a = m'.read64 a := by
  have lo := read32_congr (m := m) (m' := m') (a := a) (fun i hi => h i (by omega))
  have hi := read32_congr (m := m) (m' := m') (a := a + 4) (fun i hi => by
    rw [BitVec.add_assoc]
    have := h (4 + i) (by omega)
    rwa [show (4 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (4 + i) by
      apply BitVec.eq_of_toNat_eq; simp])
  simp only [read64]; rw [lo, hi]

/-- A load reads only its own bytes. -/
theorem load_congr (op : LOp) (m m' : Mem) (a : Word)
    (g : ∀ i < op.width.bytes, m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) :
    op.load m a = op.load m' a := by
  have h0 : m a = m' a := by simpa using g 0 (by cases op <;> decide)
  cases op <;> simp only [LOp.width, SWidth.bytes] at g <;> simp only [LOp.load]
  · simp only [read8, h0]
  · rw [read16_congr h0 (g 1 (by decide))]
  · rw [read32_congr g]
  · rw [read64_congr g]
  · simp only [read8, h0]
  · rw [read16_congr h0 (g 1 (by decide))]
  · rw [read32_congr g]

theorem add_ofNat_sub (a : Word) (i : Nat) (hi : i < 2 ^ 64) : ((a + BitVec.ofNat 64 i) - a).toNat = i := by
  rw [add_sub_self]; simp [Nat.mod_eq_of_lt hi]

/-- A load whose bytes are bytes `d, d+1, …` of `v` reads `v` shifted right by `d` bytes. -/
theorem load_of_bytes (op : LOp) (m : Mem) (a v : Word) (d : Nat)
    (h : ∀ i < op.width.bytes, m (a + BitVec.ofNat 64 i) = byteOf v (d + i)) :
    op.load m a = op.ext (v >>> (8 * d)) := by
  rw [load_congr op m (op.width.store m a (v >>> (8 * d))) a (fun i hi => by
    rw [h i hi, store_apply, add_ofNat_sub a i (by cases op <;> simp [LOp.width, SWidth.bytes] at hi <;> omega),
      if_pos hi, byteOf_shift])]
  cases op <;> simp only [LOp.width, SWidth.store, LOp.load, LOp.ext, read8_write8, read16_write16,
    read32_write32, read64_write64]

/-! ## A list of stores -/

variable {α : Type}

/-- The memory after the stores, in order. -/
def storeMem (m : Mem) (val : α → Word) (log : List (Rec α)) : Mem :=
  log.foldl (fun m r => r.w.store m r.a (val r.y)) m

theorem storeMem_apply (m : Mem) (val : α → Word) (log : List (Rec α)) (x : Word) :
    storeMem m val log x = match log.reverse.find? (·.covers x) with
      | some r => byteOf (val r.y) (x - r.a).toNat
      | none => m x := by
  induction log generalizing m with
  | nil => rfl
  | cons r l ih =>
    simp only [storeMem, List.foldl_cons] at ih ⊢
    rw [ih, List.reverse_cons, List.find?_append]
    cases (l.reverse.find? (·.covers x)) with
    | some r' => rfl
    | none =>
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      rw [store_apply]
      unfold Rec.covers
      by_cases hc : (x - r.a).toNat < r.w.bytes
      · simp only [hc, decide_true, ite_true]
      · simp only [hc, decide_false, ite_false]

theorem find?_of_imp {l : List β} {p q : β → Bool} {r : β} (h : l.find? p = some r)
    (hqp : ∀ y, q y = true → p y = true) (hr : q r = true) : l.find? q = some r := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    by_cases hp : p y = true
    · rw [List.find?_cons_of_pos hp] at h
      cases h
      rw [List.find?_cons_of_pos hr]
    · rw [List.find?_cons_of_neg hp] at h
      rw [List.find?_cons_of_neg (fun hq => hp (hqp y hq))]
      exact ih h

theorem find?_none_of_imp {l : List β} {p q : β → Bool} (h : l.find? p = none)
    (hqp : ∀ y, q y = true → p y = true) : l.find? q = none := by
  rw [List.find?_eq_none] at h ⊢
  intro y hy hq; exact h y hy (hqp y hq)

theorem covers_overlaps (r : Rec α) (a : Word) (n i : Nat) (hi : i < n) (hn : n ≤ 8)
    (h : r.covers (a + BitVec.ofNat 64 i) = true) : r.overlaps a n = true := by
  have hw : r.w.bytes ≤ 8 := by cases r.w <;> decide
  simp only [Rec.covers, Rec.overlaps, decide_eq_true_eq, Bool.or_eq_true] at h ⊢
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  have := a.isLt; have := r.a.isLt
  omega

theorem covers_of_contains (r : Rec α) (a : Word) (n i : Nat) (hi : i < n)
    (hc : (a - r.a).toNat + n ≤ r.w.bytes) :
    r.covers (a + BitVec.ofNat 64 i) = true ∧ ((a + BitVec.ofNat 64 i) - r.a).toNat = (a - r.a).toNat + i := by
  have hw : r.w.bytes ≤ 8 := by cases r.w <;> decide
  have e : ((a + BitVec.ofNat 64 i) - r.a).toNat = (a - r.a).toNat + i := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hc ⊢
    have := a.isLt; have := r.a.isLt
    omega
  refine ⟨?_, e⟩
  simp only [Rec.covers, decide_eq_true_eq, e]; omega

/-- **A load after the stores.** If the newest store sharing a byte with the load holds all of
the load's bytes, the load reads that store's value; if none shares a byte, the memory before. -/
theorem load_storeMem_some (op : LOp) (m : Mem) (val : α → Word) (log : List (Rec α)) (a : Word) (r : Rec α)
    (hf : log.reverse.find? (·.overlaps a op.width.bytes) = some r)
    (hc : (a - r.a).toNat + op.width.bytes ≤ r.w.bytes) :
    op.load (storeMem m val log) a = op.ext (val r.y >>> (8 * (a - r.a).toNat)) := by
  apply load_of_bytes
  intro i hi
  obtain ⟨hcov, he⟩ := covers_of_contains r a _ i hi hc
  rw [storeMem_apply, find?_of_imp hf (fun y hy => covers_overlaps y a _ i hi (by cases op <;> decide) hy) hcov]
  simp only [he]

theorem load_storeMem_none (op : LOp) (m : Mem) (val : α → Word) (log : List (Rec α)) (a : Word)
    (hf : log.reverse.find? (·.overlaps a op.width.bytes) = none) :
    op.load (storeMem m val log) a = op.load m a := by
  apply load_congr
  intro i hi
  rw [storeMem_apply, find?_none_of_imp hf (fun y hy => covers_overlaps y a _ i hi (by cases op <;> decide) hy)]

theorem byte_read64 (m : Mem) (a : Word) (i : Nat) (hi : i < 8) :
    byteOf (m.read64 a) i = m (a + BitVec.ofNat 64 i) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals
    simp only [byteOf, read64, read32, read16, BitVec.add_assoc, BitVec.reduceAdd]
    ext j hj
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
    simp (config := { decide := true }) [show j < 8 from hj, BitVec.getLsbD_eq_getElem]
    repeat' split
    all_goals first
      | (exfalso; omega)
      | (rw [← BitVec.getLsbD_eq_getElem hj]; congr 1; omega)
      | (simp only [BitVec.getLsbD_eq_getElem hj]; congr 1; omega)
      | (simp; congr 1; omega)
      | simp_all


theorem storeMem_far (m : Mem) (val : α → Word) (log : List (Rec α)) (x : Word)
    (h : ∀ r ∈ log, r.covers x = false) : storeMem m val log x = m x := by
  rw [storeMem_apply]
  rw [show log.reverse.find? (·.covers x) = none by
    rw [List.find?_eq_none]; intro r hr; simp [h r (List.mem_reverse.1 hr)]]

theorem byte_far (r : Rec α) (a : Word) (n i : Nat) (hi : i < n) (hn : n ≤ 8) (h : r.overlaps a n = false) :
    r.covers (a + BitVec.ofNat 64 i) = false := by
  cases hc : r.covers (a + BitVec.ofNat 64 i)
  · rfl
  · rw [covers_overlaps r a n i hi hn hc] at h; cases h

/-- An instruction fetch at `p` reads the entry memory when no store shares a byte with it. -/
theorem read32_storeMem (m : Mem) (val : α → Word) (log : List (Rec α)) (p : Word)
    (h : ∀ r ∈ log, r.overlaps p 4 = false) : (storeMem m val log).read32 p = m.read32 p :=
  read32_congr fun i hi => storeMem_far m val log _ fun r hr => byte_far r p 4 i hi (by decide) (h r hr)

theorem storeMem_congr (m : Mem) (f g : α → Word) (log : List (Rec α)) (h : ∀ r ∈ log, f r.y = g r.y) :
    storeMem m f log = storeMem m g log := by
  unfold storeMem
  induction log generalizing m with
  | nil => rfl
  | cons r log ih =>
    simp only [List.foldl_cons]
    rw [h r (List.mem_cons_self ..)]
    exact ih _ (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

theorem storeMem_map {β : Type} (m : Mem) (f : α → Word) (g : β → Word) (φ : Rec β → Rec α) (log : List (Rec β))
    (h : ∀ r ∈ log, (φ r).a = r.a ∧ (φ r).w = r.w ∧ f (φ r).y = g r.y) :
    storeMem m f (log.map φ) = storeMem m g log := by
  unfold storeMem
  induction log generalizing m with
  | nil => rfl
  | cons r log ih =>
    simp only [List.map_cons, List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := h r (List.mem_cons_self ..)
    rw [h1, h2, h3]
    exact ih _ (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

theorem storeMem_append (m : Mem) (val : α → Word) (l l' : List (Rec α)) :
    storeMem m val (l ++ l') = storeMem (storeMem m val l) val l' := by
  simp [storeMem, List.foldl_append]

theorem bytes_le8 (w : SWidth) : w.bytes ≤ 8 := by cases w <;> decide

theorem bytes_pos (w : SWidth) : 1 ≤ w.bytes := by cases w <;> decide

theorem find?_filter_of {β : Type} {p q : β → Bool} : ∀ (l : List β), (∀ y ∈ l, q y = false → p y = false) →
    (l.filter q).find? p = l.find? p
  | [], _ => rfl
  | y :: l, h => by
    have ih := find?_filter_of l (fun z hz => h z (List.mem_cons_of_mem _ hz))
    cases hq : q y
    · rw [List.filter_cons_of_neg (by simp [hq]), ih, List.find?_cons_of_neg (by simp [h y (List.mem_cons_self ..) hq])]
    · rw [List.filter_cons_of_pos hq]
      cases hp : p y
      · rw [List.find?_cons_of_neg (by simp [hp]), List.find?_cons_of_neg (by simp [hp]), ih]
      · rw [List.find?_cons_of_pos hp, List.find?_cons_of_pos hp]

theorem within_refl (r : Rec α) : r.within r = true := by
  simp [Rec.within]

theorem within_trans {r1 r2 r3 : Rec α} (h1 : r1.within r2 = true) (h2 : r2.within r3 = true) :
    r1.within r3 = true := by
  have := bytes_le8 r1.w; have := bytes_le8 r2.w; have := bytes_le8 r3.w
  simp only [Rec.within, decide_eq_true_eq, BitVec.toNat_sub] at h1 h2 ⊢
  have := r1.a.isLt; have := r2.a.isLt; have := r3.a.isLt
  omega

theorem covers_within {r r' : Rec α} (h : r.within r' = true) {x : Word} (hc : r.covers x = true) :
    r'.covers x = true := by
  have := bytes_le8 r.w; have := bytes_le8 r'.w
  simp only [Rec.within, Rec.covers, decide_eq_true_eq, BitVec.toNat_sub] at h hc ⊢
  have := r.a.isLt; have := r'.a.isLt; have := x.isLt
  omega

theorem overlaps_within {r r' : Rec α} (h : r.within r' = true) {p : Word} {n : Nat} (hn : n ≤ 8)
    (ho : r'.overlaps p n = false) : r.overlaps p n = false := by
  have := bytes_le8 r.w; have := bytes_le8 r'.w; have := bytes_pos r.w; have := bytes_pos r'.w
  simp only [Rec.within, Rec.overlaps, decide_eq_true_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    BitVec.toNat_sub] at h ho ⊢
  have := r.a.isLt; have := r'.a.isLt; have := p.isLt
  omega

/-- Dropping the records a later store covers leaves the memory as it is. -/
theorem storeMem_drop (m : Mem) (val : α → Word) (log : List (Rec α)) (r : Rec α) :
    storeMem m val (log.filter (fun r' => !r'.within r) ++ [r]) = storeMem m val (log ++ [r]) := by
  funext x
  rw [storeMem_apply, storeMem_apply]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.find?_cons]
  cases hc : r.covers x
  · simp only
    rw [← List.filter_reverse, find?_filter_of]
    intro r' _ hw
    simp only [Bool.not_eq_false', Bool.not_eq_eq_eq_not, Bool.not_true] at hw
    cases h' : r'.covers x
    · rfl
    · rw [covers_within (by simpa using hw) h'] at hc; cases hc
  · rfl

/-! ## The memory port

A port access is three words: the cell's key (an aligned address), the word read, the word written.
`portMem P ops` is byte memory `P` after the accesses' writes, in order; `PortRun ok P ops` says the
accesses run against `P`: each key is aligned and allowed by `ok`, each access reads its cell's word
in the memory the earlier accesses left, then writes its word. -/

/-- A port access's words. -/
structure PW where
  key : Word
  rd : Word
  wr : Word
  deriving DecidableEq, Repr

/-- The memory after the accesses' writes, in order. -/
def portMem (P : Mem) (ops : List PW) : Mem := ops.foldl (fun P o => P.write64 o.key o.wr) P

/-- **The accesses run against `P`**: each key aligned and allowed by `ok`, each read the cell's
word in the memory the earlier accesses left. -/
def PortRun (ok : Word → Bool) : Mem → List PW → Prop
  | _, [] => True
  | P, o :: t => ok o.key = true ∧ o.key &&& 7 = 0 ∧ o.rd = P.read64 o.key ∧ PortRun ok (P.write64 o.key o.wr) t

theorem portMem_append (P : Mem) (l t : List PW) : portMem P (l ++ t) = portMem (portMem P l) t := by
  simp [portMem, List.foldl_append]

theorem PortRun.append {ok : Word → Bool} : ∀ {P : Mem} {l t : List PW},
    PortRun ok P (l ++ t) ↔ PortRun ok P l ∧ PortRun ok (portMem P l) t
  | P, [], t => by simp [PortRun, portMem]
  | P, o :: l, t => by
    simp only [List.cons_append, PortRun]
    rw [PortRun.append]
    simp only [portMem, List.foldl_cons]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, h4⟩, h5⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

end RvLift.Arx
