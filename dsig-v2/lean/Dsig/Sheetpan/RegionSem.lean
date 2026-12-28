import Dsig.Sheetpan.Regions

/-!
# `Dsig.Sheetpan.RegionSem`: what a `Piece` says about a table

The equations a registered piece imposes on the words of its segments, over
any commutative ring `F` with a reading of words as elements of `F`. For a
`dsig-sheetpan` key `F` is `BinExt320`, a slot's five low words are its
limbs, a single word is a `GF(2^64)` element, and `frob k` is `k`
squarings. `RowBinExtRegion::check_witness` and `StructuredLinkCo::holds`
in `dsig-sheetpan/src/structured.rs` decide the same equations on a
concrete table.
-/

namespace Dsig.Sheetpan

open Lean.Grind

set_option autoImplicit false

/-- How 64-bit words denote elements of `F`. -/
structure Decode (F : Type) where
  /-- An element from its five limbs. -/
  ext : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → F
  /-- A base-field word. -/
  gf : UInt64 → F
  /-- `k` squarings. -/
  frob : Nat → F → F

/-- The words of one segment. -/
abbrev Seg := Nat → UInt64

variable {F : Type} [CommRing F]

/-- The element in slot `slot` of lane `lane`, with `2 ^ slotVars` slots to a lane. -/
def cell (d : Decode F) (slotVars : Nat) (w : Seg) (lane slot : Nat) : F :=
  let base := (lane * 2 ^ slotVars + slot) * 8
  d.ext (w base) (w (base + 1)) (w (base + 2)) (w (base + 3)) (w (base + 4))

def Term.eval (d : Decode F) (slotVars : Nat) (w : Seg) (lane : Nat) (t : Term) : F :=
  d.frob t.frob (match t.gf with
    | none => cell d slotVars w (t.lane.resolve lane) t.slot
    | some k => d.gf (w (((t.lane.resolve lane) * 2 ^ slotVars + t.slot) * 8 + k)))

def Limbs.eval (d : Decode F) (c : Limbs) : F := d.ext c.c0 c.c1 c.c2 c.c3 c.c4

def Lin.eval (d : Decode F) (slotVars : Nat) (w : Seg) (lane : Nat) (l : Lin) : F :=
  l.terms.foldr (fun t acc => t.eval d slotVars w lane + acc) (l.const.eval d)

/-- `a * b + c = 0` on every active lane. -/
def Row.Holds (d : Decode F) (slotVars : Nat) (w : Seg) (r : Row) : Prop :=
  ∀ l, r.start ≤ l → l < r.start + r.count →
    r.a.eval d slotVars w l * r.b.eval d slotVars w l + r.c.eval d slotVars w l = 0

def Region.tailEndLane (r : Region) : Nat :=
  match r.tailEnd with
  | none => 2 ^ r.laneVars
  | some e => min e (2 ^ r.laneVars)

/-- Every row, and zero high words in the unpacked slots of the tail lanes. -/
def Region.Holds (d : Decode F) (w : Seg) (r : Region) : Prop :=
  (∀ row ∈ r.rows, row.Holds d r.slotVars w) ∧
  ∀ l s, r.tailStart ≤ l → l < r.tailEndLane → s < 2 ^ r.slotVars →
    ¬ (s < 64 ∧ r.packed.toNat.testBit s) →
    ∀ k, 5 ≤ k → k < 8 → w ((l * 2 ^ r.slotVars + s) * 8 + k) = 0

def Link.Holds (seg : Nat → Seg) (l : Link) : Prop :=
  ∀ i, i < l.count → ∀ p ∈ l.pairs,
    seg l.srcSeg (l.srcBase + i * 2 ^ l.srcStride + p.1) =
      seg l.dstSeg (l.dstBase + i * 2 ^ l.dstStride + p.2)

def XorLink.Holds (seg : Nat → Seg) (t : XorLink) : Prop :=
  ∀ i, i < t.count → ∀ p ∈ t.words,
    seg t.aSeg (t.aBase + i * 2 ^ t.aStride + p.1) ^^^ seg t.bSeg (t.bBase + i * 2 ^ t.bStride + p.2.1) =
      seg t.cSeg (t.cBase + i * 2 ^ t.cStride + p.2.2)

/-- The three-word links of a piece. -/
def Piece.Tripled (seg : Nat → Seg) (p : Piece) : Prop :=
  ∀ t ∈ p.triples, t.Holds seg

/-- All regions and links of a piece, with piece-local segment `i` read as `seg i`. -/
def Piece.Holds (d : Decode F) (seg : Nat → Seg) (p : Piece) : Prop :=
  (∀ r ∈ p.regions, r.Holds d (seg r.seg)) ∧ ∀ l ∈ p.links, l.Holds seg

/-! ## Word rows, calls and statement words

`StructWordRegion::check_witness`, the coprocessors of a key (its Keccak
coprocessor for the calls named `keccakP12`) and the binding of
`dynamic_positions` decide these on a concrete table. Word
`i` of lane `l` is `w (l * 2 ^ wordVars + i)`, which is the loader's
`(l << word_vars) | i` because it rejects a term with `i ≥ 2 ^ wordVars`. -/

/-- `ops n x` is the shift whose `ShiftOp::pack` is `n`, applied to `x`. -/
def WLin.eval (ops : Nat → UInt64 → UInt64) (wordVars : Nat) (w : Seg) (lane : Nat)
    (l : WLin) : UInt64 :=
  l.terms.foldl (fun acc t => acc ^^^ ops t.op (w (t.lane.resolve lane * 2 ^ wordVars + t.word)))
    (UInt64.ofNat l.const)

/-- The cross word of a row on its active lane `l` (zero without one). -/
def WRow.crossVal (ops : Nat → UInt64 → UInt64) (seg : Nat → Seg) (r : WRow) (l : Nat) : UInt64 :=
  match r.cross with
  | none => 0
  | some x => ops x.op (seg x.seg ((x.laneBase + (l - r.start)) * 2 ^ x.wordVars + x.word))

/-- `(a & (b ⊕ cross)) ⊕ c = 0` on every active lane, the forms read in
    segment `seg s`. -/
def WRow.Holds (ops : Nat → UInt64 → UInt64) (wordVars : Nat) (seg : Nat → Seg) (s : Nat) (r : WRow) :
    Prop :=
  ∀ l, r.start ≤ l → l < r.start + r.count →
    (r.a.eval ops wordVars (seg s) l &&& (r.b.eval ops wordVars (seg s) l ^^^ r.crossVal ops seg l)) ^^^
      r.c.eval ops wordVars (seg s) l = 0

def WRegion.Holds (ops : Nat → UInt64 → UInt64) (seg : Nat → Seg) (r : WRegion) : Prop :=
  ∀ row ∈ r.rows, row.Holds ops r.wordVars seg r.seg

/-- The 25 words of segment `w` from `pos`. -/
def state25 (w : Seg) (pos : Nat) : List UInt64 := (List.range 25).map fun t => w (pos + t)

/-- Every instance's output is `perm` of its input. -/
def Perm.Holds (perm : List UInt64 → List UInt64) (w : Seg) (p : Perm) : Prop :=
  ∀ i, i < p.count → state25 w (p.dst + i * 2 ^ p.stride) = perm (state25 w (p.src + i * 2 ^ p.stride))

/-- What the coprocessor of each name enforces on the input words and the
    output words of one instance. -/
abbrev Registry := String → List UInt8 → List UInt64 → List UInt64 → Prop

/-- The words of the ranges `ps` in instance `i`. -/
def Call.words (w : Seg) (stride i : Nat) (ps : List (Nat × Nat)) : List UInt64 :=
  ps.flatMap fun p => (List.range p.2).map fun t => w (p.1 + i * 2 ^ stride + t)

/-- Every instance's input and output words are in the relation of the
    call's coprocessor. -/
def Call.Holds (R : Registry) (w : Seg) (c : Call) : Prop :=
  ∀ i, i < c.count → R c.tag c.params (Call.words w c.stride i c.ins) (Call.words w c.stride i c.outs)

theorem Call.words_one (w : Seg) (stride i base : Nat) :
    Call.words w stride i [(base, 25)] = state25 w (base + i * 2 ^ stride) := by
  simp [Call.words, state25]

/-- A Keccak-p instance holds exactly when its call does, under a registry
    in which `keccakP12` is the permutation. -/
theorem Perm.call_holds (R : Registry) (perm : List UInt64 → List UInt64)
    (hR : ∀ i o, R keccakP12 [] i o ↔ o = perm i) (w : Seg) (p : Perm) :
    p.call.Holds R w ↔ p.Holds perm w := by
  simp only [Call.Holds, Perm.Holds, Perm.call, Call.words_one, hR]

/-- Statement `x` carries the listed table words. -/
def Publish.Holds (w : Seg) (x : Nat → UInt64) (p : Publish) : Prop :=
  ∀ q ∈ p.pairs, x q.1 = w q.2

/-- The word rows of a piece, with piece-local segment `i` read as `seg i`. -/
def Piece.WordsHold (ops : Nat → UInt64 → UInt64) (seg : Nat → Seg) (p : Piece) : Prop :=
  ∀ r ∈ p.words, r.Holds ops seg

/-- The links of a piece. -/
def Piece.Linked (seg : Nat → Seg) (p : Piece) : Prop :=
  ∀ l ∈ p.links, l.Holds seg

/-- The Keccak instances of a piece. -/
def Piece.Permuted (perm : List UInt64 → List UInt64) (seg : Nat → Seg) (p : Piece) : Prop :=
  ∀ q ∈ p.perms, q.Holds perm (seg q.seg)

/-- The calls of a piece. -/
def Piece.Called (R : Registry) (seg : Nat → Seg) (p : Piece) : Prop :=
  ∀ c ∈ p.calls, c.Holds R (seg c.seg)

theorem Call.asPerm_eq {c : Call} {q : Perm} (h : c.asPerm = some q) : c = q.call := by
  unfold Call.asPerm at h
  split at h
  · rename_i src dst hi ho
    split at h
    · rename_i ht
      cases h
      cases c
      simp_all [Perm.call]
    · cases h
  · cases h

/-- The Keccak-p instances of a piece hold when its calls do, under a
    registry in which `keccakP12` enforces the permutation. Who discharges
    `hR`: the key, whose Keccak coprocessor checks the instances of its tree
    segment. -/
theorem Piece.permuted_of_called (R : Registry) (perm : List UInt64 → List UInt64)
    (hR : ∀ i o, R keccakP12 [] i o → o = perm i) (seg : Nat → Seg) (p : Piece)
    (h : p.Called R seg) : p.Permuted perm seg := by
  intro q hq
  obtain ⟨item, hitem, hsome⟩ := List.mem_filterMap.1 hq
  cases item with
  | call c =>
    have hc : c = q.call := Call.asPerm_eq hsome
    subst hc
    have := h q.call (List.mem_filterMap.2 ⟨_, hitem, rfl⟩)
    intro i hi
    have hh := hR _ _ (this i hi)
    simpa only [Perm.call, Call.words_one] using hh
  | _ => cases hsome

/-- The statement words a piece publishes. -/
def Piece.Published (seg : Nat → Seg) (x : Nat → UInt64) (p : Piece) : Prop :=
  ∀ q ∈ p.publishes, q.Holds (seg q.seg) x

/-- The readings under which the theorems about pieces are stated: zero
    limbs are zero, `frob` is repeated squaring, and `F` has characteristic 2. -/
structure Decode.Lawful (d : Decode F) : Prop where
  zero : d.ext 0 0 0 0 0 = 0
  frob : ∀ k x, d.frob k x = x ^ (2 ^ k)
  char2 : ∀ x : F, x + x = 0

theorem Lin.eval_perm (d : Decode F) (sv : Nat) (w : Seg) (lane : Nat) (c : Limbs)
    {a b : List Term} (h : a.Perm b) :
    Lin.eval d sv w lane { terms := a, const := c } = Lin.eval d sv w lane { terms := b, const := c } := by
  simp only [Lin.eval]
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y l => simp only [List.foldr_cons]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem Lin.eval_cancel (d : Decode F) (hd : d.Lawful) (sv : Nat) (w : Seg) (lane : Nat)
    (c : Limbs) : ∀ l : List Term,
    Lin.eval d sv w lane { terms := cancelPairs l, const := c } = Lin.eval d sv w lane { terms := l, const := c }
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := Lin.eval_cancel d hd sv w lane c rest
    have ih2 := Lin.eval_cancel d hd sv w lane c (b :: rest)
    simp only [Lin.eval, List.foldr_cons] at ih ih2 ⊢
    by_cases hab : a = b
    · subst hab
      simp only [cancelPairs, ite_true, ih]
      have := hd.char2 (a.eval d sv w lane); grind
    · simp only [cancelPairs, hab, ite_false, List.foldr_cons, ih2]

/-- Ordering a form as `dsig-sheetpan` does keeps its value. -/
theorem Lin.eval_canon (d : Decode F) (hd : d.Lawful) (sv : Nat) (w : Seg) (lane : Nat) (l : Lin) :
    l.canon.eval d sv w lane = l.eval d sv w lane := by
  have h := Lin.eval_cancel d hd sv w lane l.const (l.terms.mergeSort fun a b => decide (a.key ≤ b.key))
  have p := Lin.eval_perm d sv w lane l.const (List.mergeSort_perm l.terms fun a b => decide (a.key ≤ b.key))
  simp only [Lin.canon]
  exact h.trans p


/-- Read active lanes, without traversing the lanes preceding the row. -/
def Row.checkTrace [DecidableEq F] (d : Decode F) (sv : Nat) (w : Seg) (r : Row) : Bool :=
  (List.range r.count).all fun i =>
    let l := r.start + i
    decide (r.a.eval d sv w l * r.b.eval d sv w l + r.c.eval d sv w l = 0)

theorem Row.holds_of_check [DecidableEq F] {d : Decode F} {sv : Nat} {w : Seg} {r : Row}
    (h : r.checkTrace d sv w = true) : r.Holds d sv w := by
  intro l h1 h2
  simp only [Row.checkTrace, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  simpa only [Nat.add_sub_of_le h1] using h (l - r.start) (by omega)

def Region.checkTrace [DecidableEq F] (d : Decode F) (w : Seg) (r : Region) : Bool :=
  r.rows.all (fun row => row.checkTrace d r.slotVars w) &&
  (List.range (r.tailEndLane - r.tailStart)).all fun i =>
    (List.range (2 ^ r.slotVars)).all fun s =>
      decide (s < 64 ∧ r.packed.toNat.testBit s = true) ||
      (List.range 3).all fun k => decide (w (((r.tailStart + i) * 2 ^ r.slotVars + s) * 8 + (5 + k)) = 0)

theorem Region.holds_of_check [DecidableEq F] {d : Decode F} {w : Seg} {r : Region}
    (h : r.checkTrace d w = true) : r.Holds d w := by
  simp only [Region.checkTrace, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  refine ⟨fun row hr => Row.holds_of_check (h.1 row hr), ?_⟩
  intro l s hl he hs hu k hk hk'
  have hh := (h.2 (l - r.tailStart) (by omega) s hs).resolve_left hu
  simpa only [Nat.add_sub_of_le hl, Nat.add_sub_of_le hk] using hh (k - 5) (by omega)

def Piece.checkLinks (seg : Nat → Seg) (p : Piece) : Bool :=
  p.links.all fun l => (List.range l.count).all fun i => l.pairs.all fun pair =>
    decide (seg l.srcSeg (l.srcBase + i * 2 ^ l.srcStride + pair.1) =
      seg l.dstSeg (l.dstBase + i * 2 ^ l.dstStride + pair.2))

theorem Piece.linked_of_check {seg : Nat → Seg} {p : Piece} (h : p.checkLinks seg = true) :
    p.Linked seg := by
  simpa only [Piece.Linked, Link.Holds, Piece.checkLinks, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] using h

def Piece.checkTriples (seg : Nat → Seg) (p : Piece) : Bool :=
  p.triples.all fun t => (List.range t.count).all fun i => t.words.all fun x =>
    decide (seg t.aSeg (t.aBase + i * 2 ^ t.aStride + x.1) ^^^ seg t.bSeg (t.bBase + i * 2 ^ t.bStride + x.2.1) =
      seg t.cSeg (t.cBase + i * 2 ^ t.cStride + x.2.2))

theorem Piece.tripled_of_check {seg : Nat → Seg} {p : Piece} (h : p.checkTriples seg = true) :
    p.Tripled seg := by
  simpa only [Piece.Tripled, XorLink.Holds, Piece.checkTriples, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] using h

def Piece.checkTrace [DecidableEq F] (d : Decode F) (seg : Nat → Seg) (p : Piece) : Bool :=
  p.regions.all (fun r => r.checkTrace d (seg r.seg)) && p.checkLinks seg

theorem Piece.holds_of_check [DecidableEq F] {d : Decode F} {seg : Nat → Seg} {p : Piece}
    (h : p.checkTrace d seg = true) : p.Holds d seg := by
  obtain ⟨hr, hl⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨fun r hm => Region.holds_of_check (List.all_eq_true.mp hr r hm), Piece.linked_of_check hl⟩

end Dsig.Sheetpan
