import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabGadgets
import Dsig.Tactics.StdAxioms
import Dsig.Sheetpan.RegionSem

/-!
# `Dsig.Compiler.SlabPiece` — a slab circuit is a piece

`Dsig.Sheetpan.Piece` is the form a `dsig-sheetpan` key registers: word rows and field rows over
the lanes of segments, links, calls of declared coprocessors and statement words, in the order
its loader fills them. A `SlabCall.Circuit` is the form `dsig-slab` runs: AND rows over one array
of words, and calls. This module says the second is an instance of the first.

`Circuit.toPiece c v` is `c` as a piece over one segment of one lane of `2 ^ v` words: each AND
row is a word row on lane 0, with each shift named by its `ShiftOp::pack` code (`packOp`, read
back by `slabOps`); each call instance is a `Call` of the same name and parameter bytes on the
instance's words; the public words are a `Publish`.

`toPiece_holds`: a table satisfies the piece exactly when its segment satisfies the circuit, for
the statement words the piece publishes. So a theorem about a slab circuit is a theorem about
that piece, and the loader of pieces is a loader of slab circuits.

A `UniformRowBlock` whose words are slots of one power-of-two stride is a word region over the
lanes of those slots: `blockRegion` with `blockRegion_holds`. That is the form in which a
registered program carries repeated rows without writing them out.

`Circuit.toPieceB c v Rs` is `toPiece` with the circuit's blocks as those word regions
(`Circuit.blockRegions`, one slot layout per block); `toPieceB_holds`: a table satisfies it
exactly when its segment satisfies the circuit, blocks included.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabCircuit Dsig.Sheetpan

set_option autoImplicit false

/-! ## Shift codes -/

/-- `ShiftOp::pack` of `dsig_slab::word_ops`: the tag, and the amount from bit 8. -/
def packOp (op : SlabShiftOp) : Nat := op.toPair.1.toNat + op.toPair.2.toNat * 256

/-- The shift a packed code names (zero for a code that names none). -/
def slabOps (n : Nat) (x : UInt64) : UInt64 :=
  match SlabShiftOp.ofPair? (UInt8.ofNat (n % 256)) (UInt8.ofNat (n / 256)) with
  | some op => ⟨op.eval x.toBitVec⟩
  | none => 0

theorem ofPair_toPair (op : SlabShiftOp) : SlabShiftOp.ofPair? op.toPair.1 op.toPair.2 = some op := by
  cases op <;> rfl

theorem slabOps_pack (op : SlabShiftOp) (x : UInt64) :
    slabOps (packOp op) x = ⟨op.eval x.toBitVec⟩ := by
  have h1 : op.toPair.1.toNat < 256 := op.toPair.1.toNat_lt
  have h2 : (op.toPair.1.toNat + op.toPair.2.toNat * 256) % 256 = op.toPair.1.toNat := by omega
  have h3 : (op.toPair.1.toNat + op.toPair.2.toNat * 256) / 256 = op.toPair.2.toNat := by omega
  unfold slabOps packOp
  rw [h2, h3, UInt8.ofNat_toNat, UInt8.ofNat_toNat, ofPair_toPair]

/-! ## Rows -/

/-- The words of a segment as a slab witness. -/
def bits (w : Seg) : Nat → BitVec 64 := fun i => (w i).toBitVec

def toWLin (l : SlabLin) : WLin :=
  { terms := l.terms.map fun t => { word := t.1, op := packOp t.2 }, const := l.constWord.toNat }

/-- An AND row as a word row on lane 0. -/
def toWRow (r : SlabAndRow) : WRow :=
  { start := 0, count := 1, a := toWLin r.a, b := toWLin r.b, c := toWLin r.c }

theorem foldl_terms (v : Nat) (w : Seg) : ∀ (ts : List (Nat × SlabShiftOp)) (acc : UInt64),
    ((ts.map fun t => ({ word := t.1, op := packOp t.2 } : WTerm)).foldl
      (fun acc t => acc ^^^ slabOps t.op (w (t.lane.resolve 0 * 2 ^ v + t.word))) acc).toBitVec =
      ts.foldl (fun acc t => acc ^^^ t.2.eval (bits w t.1)) acc.toBitVec
  | [], _ => rfl
  | t :: ts, acc => by
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_terms v w ts]
    simp [slabOps_pack, LaneRef.resolve, bits]

theorem toWLin_eval (l : SlabLin) (v : Nat) (w : Seg) :
    (WLin.eval slabOps v w 0 (toWLin l)).toBitVec = l.eval (bits w) := by
  unfold WLin.eval toWLin SlabLin.eval
  rw [foldl_terms]
  simp

theorem toWRow_holds (r : SlabAndRow) (v : Nat) (seg : Nat → Seg) (s : Nat) :
    (toWRow r).Holds slabOps v seg s ↔ r.Sat (bits (seg s)) := by
  unfold WRow.Holds SlabAndRow.Sat
  constructor
  · intro h
    have := congrArg UInt64.toBitVec (h 0 (by simp [toWRow]) (by simp [toWRow]))
    simpa [toWRow, WRow.crossVal, toWLin_eval] using this
  · intro h l h0 h1
    have hl : l = 0 := by simp [toWRow] at h1; exact h1
    subst hl
    apply UInt64.toBitVec_inj.1
    simpa [toWRow, WRow.crossVal, toWLin_eval] using h

/-! ## Calls -/

/-- Instance `r` of a family, as a call on its words. -/
def instCall (co : Coprocessor) (f : Family) (r : Nat) : Call :=
  { seg := 0, tag := co.tag, params := co.params,
    ins := (f.inWords r).map (·, 1), outs := (f.outWords r).map (·, 1) }

def blockCalls (b : CallBlock) : List Call :=
  b.families.flatMap fun f => (List.range f.count).map (instCall b.co f)

theorem words_single (w : Seg) : ∀ is : List Nat, Call.words w 0 0 (is.map (·, 1)) = is.map w
  | [] => rfl
  | i :: is => by
    show ((List.range 1).map fun t => w (i + 0 * 2 ^ 0 + t)) ++ Call.words w 0 0 (is.map (·, 1)) =
      w i :: is.map w
    rw [words_single w is]
    simp [List.range_succ]

/-- `R` gives each coprocessor of the circuit its relation. Who discharges it: the prover that
runs the names of the circuit's coprocessors (for a key, its coprocessors' soundness). -/
def Agrees (R : Registry) (c : Circuit) : Prop :=
  ∀ b ∈ c.calls, ∀ i o, R b.co.tag b.co.params i o ↔ b.co.Rel (i.map (·.toBitVec)) (o.map (·.toBitVec))

theorem instCall_holds (R : Registry) (b : CallBlock)
    (hR : ∀ i o, R b.co.tag b.co.params i o ↔ b.co.Rel (i.map (·.toBitVec)) (o.map (·.toBitVec)))
    (f : Family) (r : Nat) (w : Seg) :
    (instCall b.co f r).Holds R w ↔ b.co.Rel ((f.inWords r).map (bits w)) ((f.outWords r).map (bits w)) := by
  have key : ∀ is : List Nat,
      (Call.words w 0 0 (is.map (·, 1))).map (·.toBitVec) = is.map (bits w) := by
    intro is
    rw [words_single, List.map_map]
    rfl
  unfold Call.Holds
  constructor
  · intro h
    have := (hR _ _).1 (h 0 (Nat.zero_lt_one))
    simp only [instCall] at this
    rw [key, key] at this
    exact this
  · intro h i hi
    have hi0 : i = 0 := by
      simp only [instCall] at hi
      omega
    subst hi0
    apply (hR _ _).2
    simp only [instCall]
    rw [key, key]
    exact h

/-! ## The piece -/

/-- What `toPiece` covers: AND rows, calls and public words. -/
def embedOk (c : Circuit) : Bool :=
  c.base.mulRows.isEmpty && c.base.shoutReads.isEmpty && c.base.blocks.isEmpty

def Circuit.wordRegion (c : Circuit) (wordVars : Nat) : WRegion :=
  { seg := 0, laneVars := 0, wordVars, rows := c.base.andRows.map toWRow }

def Circuit.publish (c : Circuit) : Publish :=
  { seg := 0, pairs := (List.range c.base.pubIoWords.length).map fun k => (k, c.base.pubIoWords.getD k 0) }

/-- The circuit as a piece over one segment of one lane of `2 ^ wordVars` words. -/
def Circuit.toPiece (c : Circuit) (wordVars : Nat) : Piece :=
  ⟨.word (c.wordRegion wordVars) :: ((c.calls.flatMap blockCalls).map Item.call ++ [.publish c.publish])⟩

theorem words_append (a b : List Item) :
    (Piece.mk (a ++ b)).words = (Piece.mk a).words ++ (Piece.mk b).words := by
  simp [Piece.words]

theorem calls_append (a b : List Item) :
    (Piece.mk (a ++ b)).calls = (Piece.mk a).calls ++ (Piece.mk b).calls := by
  simp [Piece.calls]

theorem publishes_append (a b : List Item) :
    (Piece.mk (a ++ b)).publishes = (Piece.mk a).publishes ++ (Piece.mk b).publishes := by
  simp [Piece.publishes]

theorem words_calls : ∀ l : List Call, (Piece.mk (l.map Item.call)).words = []
  | [] => rfl
  | _ :: l => words_calls l

theorem publishes_calls : ∀ l : List Call, (Piece.mk (l.map Item.call)).publishes = []
  | [] => rfl
  | _ :: l => publishes_calls l

theorem calls_calls : ∀ l : List Call, (Piece.mk (l.map Item.call)).calls = l
  | [] => rfl
  | c :: l => congrArg (c :: ·) (calls_calls l)

theorem toPiece_words (c : Circuit) (v : Nat) : (c.toPiece v).words = [c.wordRegion v] := by
  show (Piece.mk ([.word (c.wordRegion v)] ++
    ((c.calls.flatMap blockCalls).map Item.call ++ [.publish c.publish]))).words = _
  rw [words_append, words_append, words_calls]
  rfl

theorem toPiece_publishes (c : Circuit) (v : Nat) : (c.toPiece v).publishes = [c.publish] := by
  show (Piece.mk ([.word (c.wordRegion v)] ++
    ((c.calls.flatMap blockCalls).map Item.call ++ [.publish c.publish]))).publishes = _
  rw [publishes_append, publishes_append, publishes_calls]
  rfl

theorem toPiece_calls (c : Circuit) (v : Nat) : (c.toPiece v).calls = c.calls.flatMap blockCalls := by
  show (Piece.mk ([.word (c.wordRegion v)] ++
    ((c.calls.flatMap blockCalls).map Item.call ++ [.publish c.publish]))).calls = _
  rw [calls_append, calls_append, calls_calls]
  simp [Piece.calls]

/-- **A slab circuit and its piece have the same satisfying tables.** With statement words `x`,
a table whose segment 0 is `seg 0` satisfies the word rows, the calls and the published words of
`c.toPiece v` exactly when `seg 0` satisfies `c` on the public words `x 0, x 1, …`. Who
discharges `hok`: the emitter, which writes a piece only for a circuit `embedOk` accepts; `hR`
is `Agrees`. -/
theorem toPiece_holds (c : Circuit) (v : Nat) (hok : embedOk c = true) (R : Registry)
    (hR : Agrees R c) (seg : Nat → Seg) (x : Nat → UInt64) :
    ((c.toPiece v).WordsHold slabOps seg ∧ (c.toPiece v).Called R seg ∧
        (c.toPiece v).Published seg x) ↔
      c.Sat ((List.range c.base.pubIoWords.length).map fun k => (x k).toBitVec) (bits (seg 0)) := by
  unfold embedOk at hok
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
  obtain ⟨⟨hmul, hrd⟩, hblk⟩ := hok
  have hrows : (c.toPiece v).WordsHold slabOps seg ↔ ∀ r ∈ c.base.andRows, r.Sat (bits (seg 0)) := by
    unfold Piece.WordsHold
    rw [toPiece_words]
    simp only [List.mem_singleton, forall_eq, WRegion.Holds, Circuit.wordRegion, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, toWRow_holds]
  have hcalls : (c.toPiece v).Called R seg ↔ ∀ b ∈ c.calls, b.Sat (bits (seg 0)) := by
    unfold Piece.Called CallBlock.Sat
    rw [toPiece_calls]
    constructor
    · intro h b hb f hf r hr
      have hc : instCall b.co f r ∈ c.calls.flatMap blockCalls :=
        List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩⟩
      exact (instCall_holds R b (hR b hb) f r (seg 0)).1 (h _ hc)
    · intro h call hc
      obtain ⟨b, hb, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨f, hf, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
      exact (instCall_holds R b (hR b hb) f r (seg 0)).2 (h b hb f hf r (List.mem_range.1 hr))
  have hpub : (c.toPiece v).Published seg x ↔
      ∀ k, k < c.base.pubIoWords.length → x k = seg 0 (c.base.pubIoWords.getD k 0) := by
    unfold Piece.Published
    rw [toPiece_publishes]
    simp only [List.mem_singleton, forall_eq, Publish.Holds, Circuit.publish, List.mem_map,
      List.mem_range, forall_exists_index, and_imp]
    constructor
    · intro h k hk
      exact h (k, _) k hk rfl
    · rintro h q k hk rfl
      exact h k hk
  rw [hrows, hcalls, hpub]
  unfold Circuit.Sat SlabCircuit.Sat
  simp only [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, hblk, hmul, hrd, List.flatMap_nil,
    List.nil_append, List.length_map, List.length_range, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, true_and, List.getElem_map, List.getElem_range]
  constructor
  · rintro ⟨hr, hc, hp⟩
    refine ⟨⟨fun k hk _ => ?_, hr⟩, hc⟩
    have := hp k hk
    simp only [bits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this ⊢
    rw [this]
  · rintro ⟨⟨hp, hr⟩, hc⟩
    refine ⟨hr, hc, fun k hk => ?_⟩
    have := hp k hk hk
    apply UInt64.toBitVec_inj.1
    simp only [bits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this ⊢
    exact this.symm

/-- A front end's theorem about a circuit, stated of its piece. -/
theorem toPiece_carries (c : Circuit) (v : Nat) (hok : embedOk c = true) (R : Registry)
    (hR : Agrees R c) (seg : Nat → Seg) (x : Nat → UInt64) (Spec : Prop)
    (hspec : ∀ w, c.Sat ((List.range c.base.pubIoWords.length).map fun k => (x k).toBitVec) w → Spec)
    (hw : (c.toPiece v).WordsHold slabOps seg) (hc : (c.toPiece v).Called R seg)
    (hp : (c.toPiece v).Published seg x) : Spec :=
  hspec _ ((toPiece_holds c v hok R hR seg x).1 ⟨hw, hc, hp⟩)

/-- The registry that gives each name the relation of the circuit's coprocessor of that name. -/
def Circuit.registry (c : Circuit) : Registry := fun tag params i o =>
  ∃ b ∈ c.calls, b.co.tag = tag ∧ b.co.params = params ∧ b.co.Rel (i.map (·.toBitVec)) (o.map (·.toBitVec))

/-- A circuit whose coprocessors of one name have one relation agrees with its own registry. -/
theorem agrees_registry (c : Circuit)
    (h : ∀ b ∈ c.calls, ∀ b' ∈ c.calls, b.co.tag = b'.co.tag → b.co.params = b'.co.params →
      b.co.Rel = b'.co.Rel) : Agrees c.registry c := by
  intro b hb i o
  constructor
  · rintro ⟨b', hb', ht, hp, hrel⟩
    rw [h b hb b' hb' ht.symm hp.symm]
    exact hrel
  · intro hrel
    exact ⟨b, hb, rfl, rfl, hrel⟩

/-! ## The passes keep a circuit a piece -/

/-- A lift keeps a circuit a piece when the circuit has no multiplication rows, lookup reads or
blocks: the lift moves none of them in and leaves the rest as it was. -/
theorem lift_embedOk {co : Coprocessor} (g : Gadget co) (bases : List Nat) (c : SlabCircuit)
    (c' : Circuit) (h : lift g bases c = some c') (hc : embedOk ⟨c, []⟩ = true) :
    embedOk c' = true := by
  unfold lift at h
  by_cases hok : liftOk g.toSlot bases c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact hc
  · simp [hok] at h

theorem compact_embedOk (c c' : Circuit) (h : c.compact = some c') (hc : embedOk c = true) :
    embedOk c' = true := by
  unfold Circuit.compact at h
  by_cases hok : c.compactOk = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [embedOk, Bool.and_eq_true, List.isEmpty_iff] at hc ⊢
    simp [Circuit.rename, hc.1.1, hc.1.2]
  · simp [hok] at h

/-! ## Uniform blocks as regions over lanes

A block whose words are slots of `2 ^ k` words from slot `s0` (each word code is a word of the
instance's slot, stride `2 ^ k`, or one word shared by all instances, stride `0`) is `count`
lanes of a word region with `wordVars := k`: instance `r` is lane `s0 + r`. The template is
written once; nothing is unrolled. -/

/-- The term of a block word under shift `op`. -/
def refTerm (k s0 : Nat) (op : SlabShiftOp) : BlockRef → Option WTerm
  | .affine off stride =>
    if stride = 2 ^ k ∧ s0 * 2 ^ k ≤ off then some { word := off - s0 * 2 ^ k, op := packOp op }
    else if stride = 0 then
      some { word := off % 2 ^ k, op := packOp op, lane := .fixed (off / 2 ^ k) }
    else none
  | .index => none

theorem refTerm_eval {k s0 : Nat} {op : SlabShiftOp} {ref : BlockRef} {t : WTerm}
    (h : refTerm k s0 op ref = some t) (idxBase r : Nat) (w : Seg) :
    (slabOps t.op (w (t.lane.resolve (s0 + r) * 2 ^ k + t.word))).toBitVec =
      op.eval (ref.value idxBase r (bits w)) := by
  cases ref with
  | index => cases h
  | affine off stride =>
    simp only [refTerm] at h
    split at h
    · rename_i hc
      cases h
      have e : (s0 + r) * 2 ^ k + (off - s0 * 2 ^ k) = off + r * 2 ^ k := by
        rw [Nat.add_mul]
        omega
      simp only [slabOps_pack, LaneRef.resolve, BlockRef.value, bits, e, hc.1]
    · split at h
      · rename_i hz
        cases h
        simp only [slabOps_pack, LaneRef.resolve, BlockRef.value, bits, hz, Nat.mul_zero,
          Nat.add_zero, Nat.div_add_mod']
      · cases h

def blockTerms (k s0 : Nat) (refs : List BlockRef) : List (Nat × SlabShiftOp) → Option (List WTerm)
  | [] => some []
  | t :: ts =>
    match refs[t.1]?, blockTerms k s0 refs ts with
    | some ref, some rest => (refTerm k s0 t.2 ref).map (· :: rest)
    | _, _ => none

theorem blockTerms_eval (b : UniformRowBlock) (k s0 r : Nat) (w : Seg) :
    ∀ (ts : List (Nat × SlabShiftOp)) (ws : List WTerm) (acc : UInt64),
      blockTerms k s0 b.refs ts = some ws →
      (ws.foldl (fun acc t => acc ^^^ slabOps t.op (w (t.lane.resolve (s0 + r) * 2 ^ k + t.word)))
        acc).toBitVec =
        ts.foldl (fun acc t => acc ^^^ t.2.eval (b.view r (bits w) t.1)) acc.toBitVec
  | [], ws, acc, h => by
    cases h
    rfl
  | t :: ts, ws, acc, h => by
    unfold blockTerms at h
    split at h
    · rename_i ref rest href hrest
      obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [List.foldl_cons]
      rw [blockTerms_eval b k s0 r w ts rest _ hrest, UInt64.toBitVec_xor,
        refTerm_eval ht' b.idxBase r w]
      simp only [UniformRowBlock.view, href]
    · cases h

def blockLin (k s0 : Nat) (refs : List BlockRef) (l : SlabLin) : Option WLin :=
  (blockTerms k s0 refs l.terms).map fun ts => { terms := ts, const := l.constWord.toNat }

theorem blockLin_eval (b : UniformRowBlock) (k s0 r : Nat) (w : Seg) {l : SlabLin} {L : WLin}
    (h : blockLin k s0 b.refs l = some L) :
    (WLin.eval slabOps k w (s0 + r) L).toBitVec = l.eval (b.view r (bits w)) := by
  obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold WLin.eval SlabLin.eval
  rw [blockTerms_eval b k s0 r w l.terms ts _ hts]
  simp

/-- A template row on the lanes of the block's instances. -/
def blockRow (k s0 : Nat) (b : UniformRowBlock) (row : SlabAndRow) : Option WRow :=
  match blockLin k s0 b.refs row.a, blockLin k s0 b.refs row.b, blockLin k s0 b.refs row.c with
  | some a, some b', some c => some { start := s0, count := b.count, a, b := b', c }
  | _, _, _ => none

theorem blockRow_holds (b : UniformRowBlock) (k s0 : Nat) {row : SlabAndRow} {R : WRow}
    (h : blockRow k s0 b row = some R) (seg : Nat → Seg) :
    R.Holds slabOps k seg 0 ↔ ∀ r, r < b.count → row.Sat (b.view r (bits (seg 0))) := by
  unfold blockRow at h
  split at h
  · rename_i A B C hA hB hC
    cases h
    unfold WRow.Holds SlabAndRow.Sat
    constructor
    · intro hh r hr
      have := congrArg UInt64.toBitVec (hh (s0 + r) (Nat.le_add_right _ _) (Nat.add_lt_add_left hr _))
      simpa [WRow.crossVal, blockLin_eval b k s0 r (seg 0) hA, blockLin_eval b k s0 r (seg 0) hB,
        blockLin_eval b k s0 r (seg 0) hC] using this
    · intro hh l h0 h1
      have h0' : s0 ≤ l := h0
      have h1' : l < s0 + b.count := h1
      obtain ⟨r, rfl⟩ : ∃ r, l = s0 + r := ⟨l - s0, by omega⟩
      have := hh r (by omega)
      apply UInt64.toBitVec_inj.1
      simpa [WRow.crossVal, blockLin_eval b k s0 r (seg 0) hA, blockLin_eval b k s0 r (seg 0) hB,
        blockLin_eval b k s0 r (seg 0) hC] using this
  · cases h

def blockRows (k s0 : Nat) (b : UniformRowBlock) : List SlabAndRow → Option (List WRow)
  | [] => some []
  | row :: rows =>
    match blockRow k s0 b row, blockRows k s0 b rows with
    | some R, some Rs => some (R :: Rs)
    | _, _ => none

theorem blockRows_holds (b : UniformRowBlock) (k s0 : Nat) (seg : Nat → Seg) :
    ∀ (rows : List SlabAndRow) (Rs : List WRow), blockRows k s0 b rows = some Rs →
      ((∀ R ∈ Rs, R.Holds slabOps k seg 0) ↔
        ∀ r, r < b.count → ∀ row ∈ rows, row.Sat (b.view r (bits (seg 0))))
  | [], Rs, h => by
    cases h
    simp
  | row :: rows, Rs, h => by
    unfold blockRows at h
    split at h
    · rename_i R Rs' hR hRs
      cases h
      have ih := blockRows_holds b k s0 seg rows Rs' hRs
      have h1 := blockRow_holds b k s0 hR seg
      simp only [List.mem_cons, forall_eq_or_imp, ih, h1]
      constructor
      · rintro ⟨ha, hb⟩ r hr
        exact ⟨ha r hr, hb r hr⟩
      · intro hh
        exact ⟨fun r hr => (hh r hr).1, fun r hr => (hh r hr).2⟩
    · cases h

/-- The block as a word region of `2 ^ laneVars` lanes of `2 ^ k` words over segment 0: instance
`r` is lane `s0 + r`. `none` if a word of the block is not a slot word or a shared word, or the
block has lookup reads. -/
def blockRegion (k s0 laneVars : Nat) (b : UniformRowBlock) : Option WRegion :=
  if b.templateShoutReads.isEmpty then
    (blockRows k s0 b b.templateAndRows).map fun rows => { seg := 0, laneVars, wordVars := k, rows }
  else none

/-- **A uniform block and its region have the same satisfying tables**: the region's rows hold
on the lanes of the block's instances exactly when every instance of the block holds. Who
discharges `h`: the emitter, which writes the region `blockRegion` returns. -/
theorem blockRegion_holds (b : UniformRowBlock) (k s0 laneVars : Nat) {R : WRegion}
    (h : blockRegion k s0 laneVars b = some R) (tables : List ShoutTableDecl) (seg : Nat → Seg) :
    R.Holds slabOps seg ↔ b.Sat tables (bits (seg 0)) := by
  unfold blockRegion at h
  split at h
  · rename_i hrd
    obtain ⟨rows, hrows, rfl⟩ := Option.map_eq_some_iff.1 h
    have hrd' : b.templateShoutReads = [] := List.isEmpty_iff.1 hrd
    unfold WRegion.Holds UniformRowBlock.Sat
    rw [blockRows_holds b k s0 seg _ rows hrows]
    simp [hrd']
  · cases h

/-! ## A circuit with blocks is a piece -/

/-- The circuit's blocks as word regions over the slots `lay` gives each: `(k, s0)`, slots of
`2 ^ k` words from slot `s0`. -/
def Circuit.blockRegions (c : Circuit) (v : Nat) (lay : List (Nat × Nat)) : Option (List WRegion) :=
  if lay.length = c.base.blocks.length then
    (c.base.blocks.zip lay).mapM fun p => blockRegion p.2.1 p.2.2 (v - p.2.1) p.1
  else none

/-- `toPiece` with the word regions `Rs` after the flat rows. -/
def Circuit.toPieceB (c : Circuit) (v : Nat) (Rs : List WRegion) : Piece :=
  ⟨.word (c.wordRegion v) :: (Rs.map Item.word ++ ((c.calls.flatMap blockCalls).map Item.call ++
    [.publish c.publish]))⟩

/-- What `toPieceB` covers: AND rows, blocks without lookup reads, calls and public words. -/
def embedBOk (c : Circuit) : Bool :=
  c.base.mulRows.isEmpty && c.base.shoutReads.isEmpty && c.base.blocks.all (·.templateShoutReads.isEmpty)

theorem words_words : ∀ l : List WRegion, (Piece.mk (l.map Item.word)).words = l
  | [] => rfl
  | r :: l => congrArg (r :: ·) (words_words l)

theorem calls_words : ∀ l : List WRegion, (Piece.mk (l.map Item.word)).calls = []
  | [] => rfl
  | _ :: l => calls_words l

theorem publishes_words : ∀ l : List WRegion, (Piece.mk (l.map Item.word)).publishes = []
  | [] => rfl
  | _ :: l => publishes_words l

theorem toPieceB_parts (c : Circuit) (v : Nat) (Rs : List WRegion) :
    (c.toPieceB v Rs).words = (c.toPiece v).words ++ Rs ∧ (c.toPieceB v Rs).calls = (c.toPiece v).calls ∧
      (c.toPieceB v Rs).publishes = (c.toPiece v).publishes := by
  have e : c.toPieceB v Rs = Piece.mk ([.word (c.wordRegion v)] ++ (Rs.map Item.word ++
      ((c.calls.flatMap blockCalls).map Item.call ++ [.publish c.publish]))) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e, words_append, words_append, words_append, words_words, words_calls, toPiece_words]
    simp [Piece.words]
  · rw [e, calls_append, calls_append, calls_append, calls_words, calls_calls, toPiece_calls]
    simp [Piece.calls]
  · rw [e, publishes_append, publishes_append, publishes_append, publishes_words, publishes_calls,
      toPiece_publishes]
    simp [Piece.publishes]

theorem unrollReads_nil' (b : UniformRowBlock) (h : b.templateShoutReads = []) :
    b.unrollReads = [] := by
  unfold UniformRowBlock.unrollReads
  rw [h]
  simp

theorem mapM_regions (v : Nat) (seg : Nat → Seg) (tables : List ShoutTableDecl) :
    ∀ (l : List (UniformRowBlock × Nat × Nat)) (Rs : List WRegion),
      l.mapM (fun p => blockRegion p.2.1 p.2.2 (v - p.2.1) p.1) = some Rs →
      ((∀ R ∈ Rs, R.Holds slabOps seg) ↔ ∀ p ∈ l, p.1.Sat tables (bits (seg 0)))
  | [], Rs, h => by simp at h; subst h; simp
  | p :: l, Rs, h => by
    rw [List.mapM_cons] at h
    cases hR : blockRegion p.2.1 p.2.2 (v - p.2.1) p.1 with
    | none => simp [hR] at h
    | some R =>
    cases hRs' : l.mapM (fun p => blockRegion p.2.1 p.2.2 (v - p.2.1) p.1) with
    | none => simp [hR, hRs'] at h
    | some Rs' =>
    have h' : R :: Rs' = Rs := by simpa [hR, hRs'] using h
    subst h'
    have ih := mapM_regions v seg tables l Rs' hRs'
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [blockRegion_holds p.1 _ _ _ hR tables seg, ih]

theorem blockRegions_holds (c : Circuit) (v : Nat) (lay : List (Nat × Nat)) (Rs : List WRegion)
    (h : c.blockRegions v lay = some Rs) (tables : List ShoutTableDecl) (seg : Nat → Seg) :
    (∀ R ∈ Rs, R.Holds slabOps seg) ↔ ∀ b ∈ c.base.blocks, b.Sat tables (bits (seg 0)) := by
  unfold Circuit.blockRegions at h
  split at h
  · rename_i hl
    rw [mapM_regions v seg tables _ Rs h]
    constructor
    · intro hz b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have := hz (c.base.blocks[i], lay[i]) (by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp; omega, by simp [List.getElem_zip]⟩)
      exact this
    · intro hb p hp
      exact hb p.1 (List.of_mem_zip hp).1
  · cases h

/-- The circuit without its blocks. -/
def Circuit.flat (c : Circuit) : Circuit := { c with base := { c.base with blocks := [] } }

theorem sat_flat (c : Circuit) (hok : embedBOk c = true) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    c.Sat pubIo w ↔ c.flat.Sat pubIo w ∧ ∀ b ∈ c.base.blocks, b.Sat [] w := by
  unfold embedBOk at hok
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hok
  obtain ⟨⟨hmul, hrd⟩, hblk⟩ := hok
  have hb : ∀ b ∈ c.base.blocks, b.Sat [] w ↔ ∀ r ∈ b.unrollAnd, r.Sat w := by
    intro b hb'
    rw [Dsig.Compiler.SlabGadgets.UniformRowBlock.sat_iff_unrolled b w [],
      unrollReads_nil' b (hblk b hb')]
    simp
  unfold Circuit.Sat SlabCircuit.Sat Circuit.flat
  simp only [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, List.mem_append, List.mem_flatMap,
    List.flatMap_nil, List.nil_append, hmul, hrd, List.not_mem_nil, false_imp_iff, implies_true]
  constructor
  · rintro ⟨⟨hl, hp, hr, _, _⟩, hc⟩
    exact ⟨⟨⟨hl, hp, fun r h => hr r (.inr h), trivial, by simp⟩, hc⟩,
      fun b hb' => (hb b hb').2 fun r h => hr r (.inl ⟨b, hb', h⟩)⟩
  · rintro ⟨⟨⟨hl, hp, hr, _, _⟩, hc⟩, hbs⟩
    refine ⟨⟨hl, hp, fun r h => ?_, trivial, fun rd h => ?_⟩, hc⟩
    · rcases h with ⟨b, hb', h⟩ | h
      · exact (hb b hb').1 (hbs b hb') r h
      · exact hr r h
    · rcases h with ⟨b, _, h⟩ | h
      · rw [unrollReads_nil' b (hblk b ‹_›)] at h; cases h
      · cases h

/-- **A slab circuit with blocks and its piece have the same satisfying tables.** Who discharges
`hok` and `hB`: the emitter, which writes a piece only when both checks pass; `hR` is `Agrees`. -/
theorem toPieceB_holds (c : Circuit) (v : Nat) (lay : List (Nat × Nat)) (Rs : List WRegion)
    (hok : embedBOk c = true) (hB : c.blockRegions v lay = some Rs) (R : Registry)
    (hR : Agrees R c) (seg : Nat → Seg) (x : Nat → UInt64) :
    ((c.toPieceB v Rs).WordsHold slabOps seg ∧ (c.toPieceB v Rs).Called R seg ∧
        (c.toPieceB v Rs).Published seg x) ↔
      c.Sat ((List.range c.base.pubIoWords.length).map fun k => (x k).toBitVec) (bits (seg 0)) := by
  have hokf : embedOk c.flat = true := by
    unfold embedBOk at hok
    simp only [Bool.and_eq_true] at hok
    simp [embedOk, Circuit.flat, hok.1.1, hok.1.2]
  have hflat := toPiece_holds c.flat v hokf R hR seg x
  have ep : c.flat.toPiece v = c.toPiece v := rfl
  rw [ep, show c.flat.base.pubIoWords = c.base.pubIoWords from rfl] at hflat
  obtain ⟨hw, hc, hp⟩ := toPieceB_parts c v Rs
  have hwords : (c.toPieceB v Rs).WordsHold slabOps seg ↔
      (c.toPiece v).WordsHold slabOps seg ∧ ∀ R ∈ Rs, R.Holds slabOps seg := by
    unfold Piece.WordsHold
    rw [hw]
    simp only [List.mem_append]
    constructor
    · intro h; exact ⟨fun r hr => h r (.inl hr), fun r hr => h r (.inr hr)⟩
    · rintro ⟨h1, h2⟩ r (hr | hr)
      · exact h1 r hr
      · exact h2 r hr
  have hcall : (c.toPieceB v Rs).Called R seg ↔ (c.toPiece v).Called R seg := by
    unfold Piece.Called; rw [hc]
  have hpub : (c.toPieceB v Rs).Published seg x ↔ (c.toPiece v).Published seg x := by
    unfold Piece.Published; rw [hp]
  rw [hwords, hcall, hpub, sat_flat c hok, ← hflat, blockRegions_holds c v lay Rs hB [] seg]
  constructor
  · rintro ⟨⟨a, b⟩, d, e⟩; exact ⟨⟨a, d, e⟩, b⟩
  · rintro ⟨⟨a, d, e⟩, b⟩; exact ⟨⟨a, b⟩, d, e⟩

end Dsig.Compiler.SlabCall

#assert_std_axioms Dsig.Compiler.SlabCall.toPieceB_holds Dsig.Compiler.SlabCall.toPiece_holds
