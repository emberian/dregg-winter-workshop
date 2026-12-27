import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabGadgets
import Std.Data.HashSet
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabBlock` — repeated rows become one uniform block

A front end that calls one gadget `n` times writes its rows `n` times. `formBlock b c` replaces
the rows of `c` that are the instances of the block `b` by `b` itself: the template is written
once, whatever `n` is. It checks that every instance row and lookup read of `b` is a row or a read
of `c` (`formOk`), so `b` may come from any search; a block whose instances are not in the
circuit is refused.

`formBlock_sat`: the circuit with the block has the same satisfying witnesses as the circuit it
came from, on the same words. No word moves and none is added, so a front end's theorem, its
public words and its run order stand as they are.

`templateOf rows lo size stride count` proposes the block whose instance 0 is `rows`: the words
`lo ≤ i < lo + size` are the instance's slot and move by `stride` per instance; any other word
the rows read is shared by all instances. `formBlock` decides whether the proposal is right.

Two passes make the copies of a gadget into instances of one template, each with a soundness
theorem (a witness of the output gives one of the input) and a completeness theorem (a witness of
the input gives one of the output), so a front end's theorem carries over and the prover still
has a witness:

* `rewire subs pairs n c`: each `(old, new)` of `subs` replaces rows `old` of `c` by rows `new`
  that read fresh port words where `old` reads its caller's words, and each pair `(y, x)` adds the
  row `y = x`. It checks that `new` with every port word read as its source is `old`
  (`rewireOk`), so each copy may read its inputs at the same place in its own slot, whichever
  caller words they are, even when one caller word feeds two inputs.
* `relayout ρ ρ' n c`: `Circuit.rename` by `ρ`, checked to be undone by `ρ'` on every word the
  circuit reads, so each copy's words can be moved to its slot of a power-of-two stride.

A block is then a word region over lanes (`SlabPiece.blockRegion`) and a block of a cycle
program (`SlabCall.ofUniform`).
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

deriving instance Hashable for SlabShiftOp, SlabLin, SlabAndRow, ShoutReadRow

/-- What `formBlock` checks: each instance row and each instance read of `b` is a row or a read
of the circuit, and a block with template reads has an instance. -/
def formOk (b : UniformRowBlock) (c : Circuit) : Bool :=
  let rows : Std.HashSet SlabAndRow := Std.HashSet.ofList c.base.andRows
  let reads : Std.HashSet ShoutReadRow := Std.HashSet.ofList c.base.shoutReads
  (b.templateShoutReads.isEmpty || decide (0 < b.count)) &&
  b.unrollAnd.all rows.contains && b.unrollReads.all reads.contains

/-- Replace the instance rows and reads of `b` in `c` by the block `b`. -/
def formBlock (b : UniformRowBlock) (c : Circuit) : Option Circuit :=
  if formOk b c then
    let inst : Std.HashSet SlabAndRow := Std.HashSet.ofList b.unrollAnd
    let instR : Std.HashSet ShoutReadRow := Std.HashSet.ofList b.unrollReads
    some { c with base := { c.base with
      andRows := c.base.andRows.filter fun r => !inst.contains r
      shoutReads := c.base.shoutReads.filter fun r => !instR.contains r
      blocks := b :: c.base.blocks } }
  else none

theorem unrollReads_nil (b : UniformRowBlock) (h : b.templateShoutReads = []) :
    b.unrollReads = [] := by
  unfold UniformRowBlock.unrollReads
  rw [h]
  simp

/-- A block with an instance and no instance reads has no template reads. -/
theorem template_nil_of_unroll (b : UniformRowBlock) (hc : 0 < b.count) (h : b.unrollReads = []) :
    b.templateShoutReads = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro rd hrd
  have : b.instRead 0 rd ∈ b.unrollReads :=
    List.mem_flatMap.2 ⟨0, List.mem_range.2 hc, List.mem_map.2 ⟨rd, hrd, rfl⟩⟩
  rw [h] at this
  cases this

/-- **A circuit with a formed block has the same satisfying witnesses.** Who discharges `h`:
the emitter, which writes the circuit `formBlock` returns. -/
theorem formBlock_sat (b : UniformRowBlock) (c c' : Circuit) (h : formBlock b c = some c')
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : c'.Sat pubIo w ↔ c.Sat pubIo w := by
  unfold formBlock at h
  by_cases hok : formOk b c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold formOk at hok
    simp only [Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
      List.contains_iff_mem] at hok
    obtain ⟨⟨_, hsub⟩, hsubR⟩ := hok
    unfold Circuit.Sat SlabCircuit.Sat
    simp only [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, List.flatMap_cons,
      List.mem_append, List.mem_filter, Bool.not_eq_true', Std.HashSet.contains_ofList]
    constructor
    · rintro ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩
      refine ⟨⟨hl, hp, fun r hr => ?_, hmul, fun rd hrd => ?_⟩, hcalls⟩
      · rcases hr with hr | hr
        · exact hrows r (.inl (.inr hr))
        · by_cases hin : r ∈ b.unrollAnd
          · exact hrows r (.inl (.inl hin))
          · exact hrows r (.inr ⟨hr, by simpa using hin⟩)
      · rcases hrd with hrd | hrd
        · exact hreads rd (.inl (.inr hrd))
        · by_cases hin : rd ∈ b.unrollReads
          · exact hreads rd (.inl (.inl hin))
          · exact hreads rd (.inr ⟨hrd, by simpa using hin⟩)
    · rintro ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩
      refine ⟨⟨hl, hp, fun r hr => ?_, hmul, fun rd hrd => ?_⟩, hcalls⟩
      · rcases hr with (hr | hr) | hr
        · exact hrows r (.inr (hsub r hr))
        · exact hrows r (.inl hr)
        · exact hrows r (.inr hr.1)
      · rcases hrd with (hrd | hrd) | hrd
        · exact hreads rd (.inr (hsubR rd hrd))
        · exact hreads rd (.inl hrd)
        · exact hreads rd (.inr hrd.1)
  · simp [hok] at h

/-- A front end's theorem about a circuit holds of the circuit with the block. -/
theorem formBlock_carries (b : UniformRowBlock) (c c' : Circuit) (h : formBlock b c = some c')
    (pubIo : List (BitVec 64)) (Spec : Prop) (hspec : ∀ w, c.Sat pubIo w → Spec)
    (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) : Spec :=
  hspec w ((formBlock_sat b c c' h pubIo w).1 hs)

/-! ## Giving each copy its own port words -/

instance (n : Nat) (l : SlabLin) : Decidable (l.Bounded n) := by
  unfold SlabLin.Bounded; infer_instance

instance (n : Nat) (r : SlabAndRow) : Decidable (r.Bounded n) := by
  unfold SlabAndRow.Bounded; infer_instance

instance (n : Nat) (r : SlabMul64Row) : Decidable (r.Bounded n) := by
  unfold SlabMul64Row.Bounded; infer_instance

instance (n : Nat) (t : ShoutTableDecl) : Decidable (t.WF n) := by
  obtain ⟨ab, tw, src⟩ := t
  cases src <;> (simp only [ShoutTableDecl.WF]; infer_instance)

instance (n m : Nat) (rd : ShoutReadRow) : Decidable (rd.Bounded n m) := by
  unfold ShoutReadRow.Bounded; infer_instance

instance (c : SlabCircuit) : Decidable c.WF := by
  unfold SlabCircuit.WF; infer_instance

instance (n : Nat) (b : CallBlock) : Decidable (b.WF n) := by
  unfold CallBlock.WF; infer_instance

instance (c : Circuit) : Decidable c.WF := by
  unfold Circuit.WF; infer_instance

theorem bounded_words {n : Nat} {l : SlabLin} (h : l.Bounded n) : ∀ i ∈ linWords l, i < n := by
  intro i hi
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
  exact h t ht

theorem row_bounded_words {n : Nat} {r : SlabAndRow} (h : r.Bounded n) :
    ∀ i ∈ rowWords r, i < n := by
  intro i hi
  simp only [rowWords, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · exact bounded_words h.1 i hi
  · exact bounded_words h.2.1 i hi
  · exact bounded_words h.2.2 i hi

/-- A lookup read satisfied by `w` is satisfied by any witness that agrees with `w` below `n`,
when the read and the tables stay below `n`. -/
theorem read_sat_below {n : Nat} {tables : List ShoutTableDecl} {rd : ShoutReadRow}
    {w w' : Nat → BitVec 64} (hw : ∀ i, i < n → w' i = w i) (hb : rd.Bounded n tables.length)
    (ht : ∀ t ∈ tables, t.WF n) (h : rd.Sat tables w) : rd.Sat tables w' := by
  obtain ⟨decl, hd, hlen, haddr, hvals⟩ := h
  have ea : rd.addr.eval w' = rd.addr.eval w :=
    eval_congr fun i hi => hw i (bounded_words hb.2.1 i hi)
  refine ⟨decl, hd, hlen, by rw [ea]; exact haddr, fun j hj => ?_⟩
  have ev : (rd.vals[j]).eval w' = (rd.vals[j]).eval w :=
    eval_congr fun i hi => hw i (bounded_words (hb.2.2 _ (List.getElem_mem hj)) i hi)
  rw [ev, ea, hvals j hj]
  have hwf := ht decl (List.mem_of_getElem? hd)
  obtain ⟨ab, tw, src⟩ := decl
  cases src with
  | publicTable rows => rfl
  | witnessSlice off =>
    simp only [ShoutTableDecl.WF] at hwf
    simp only [ShoutTableDecl.entryWord]
    symm
    apply hw
    have hj' : j < tw := by simpa [hlen] using hj
    have h1 : ((rd.addr.eval w).toNat + 1) * tw ≤ 2 ^ ab * tw := Nat.mul_le_mul_right _ haddr
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega

/-- The caller word a port word stands for: the source of the first pair at it, or itself. -/
def portSrc (pairs : List (Nat × Nat)) (i : Nat) : Nat :=
  match pairs.find? fun p => p.1 == i with
  | some p => p.2
  | none => i

/-- What `rewire` checks: each `new` with its port words read as their sources is `old`, every
`old` row is a row of the circuit, every pair's port is above the circuit's words and its source
is one of them, each port has one pair, and the circuit reads only its own words. -/
def rewireOk (subs : List (List SlabAndRow × List SlabAndRow)) (pairs : List (Nat × Nat))
    (c : Circuit) : Bool :=
  let rows : Std.HashSet SlabAndRow := Std.HashSet.ofList c.base.andRows
  subs.all (fun s => s.2.map (renRow (portSrc pairs)) == s.1 && s.1.all rows.contains) &&
  pairs.all (fun p => decide (c.base.numWords ≤ p.1) && decide (p.2 < c.base.numWords) &&
    (pairs.find? fun q => q.1 == p.1) == some p) &&
  decide c.WF

/-- Replace the rows `old` of each `(old, new)` by `new`, and add `y = x` for each pair `(y, x)`.
The result has `max numWords n` words, so `n` makes room for the ports. -/
def rewire (subs : List (List SlabAndRow × List SlabAndRow)) (pairs : List (Nat × Nat)) (n : Nat)
    (c : Circuit) : Option Circuit :=
  if rewireOk subs pairs c then
    let old : Std.HashSet SlabAndRow := Std.HashSet.ofList (subs.flatMap (·.1))
    some { c with base := { c.base with
      numWords := Nat.max c.base.numWords n
      andRows := c.base.andRows.filter (fun r => !old.contains r) ++ subs.flatMap (·.2) ++
        pairs.map fun p => SlabAndRow.eqLin (SlabLin.word p.1) (SlabLin.word p.2) } }
  else none

theorem portSrc_eq {pairs : List (Nat × Nat)} {w : Nat → BitVec 64}
    (h : ∀ p ∈ pairs, w p.1 = w p.2) (i : Nat) : w (portSrc pairs i) = w i := by
  unfold portSrc
  cases hf : pairs.find? fun p => p.1 == i with
  | none => rfl
  | some p =>
    have he : p.1 = i := by simpa using List.find?_some hf
    simp only
    rw [← h p (List.mem_of_find?_eq_some hf), he]

/-- The last guard of the rewriter checks the whole source, including calls and
the unrolled reads of uniform blocks. -/
theorem rewire_wf {subs : List (List SlabAndRow × List SlabAndRow)} {pairs : List (Nat × Nat)}
    {n : Nat} {c c' : Circuit} (h : rewire subs pairs n c = some c') : c.WF := by
  unfold rewire at h
  split at h
  · rename_i ok
    unfold rewireOk at ok
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  · cases h

theorem rewire_read_bounded {subs : List (List SlabAndRow × List SlabAndRow)} {pairs : List (Nat × Nat)}
    {n : Nat} {c c' : Circuit} (h : rewire subs pairs n c = some c') {r : ShoutReadRow}
    (hr : r ∈ c.base.allShoutReads) : r.Bounded c.base.numWords c.base.shoutTables.length :=
  (rewire_wf h).1.2.2.2.2 r hr

/-- **Rewiring is a backward simulation on the same words**: a satisfying witness of the rewired
circuit satisfies the original. Who discharges `h`: the emitter, which writes the circuit `rewire`
returns. -/
theorem rewire_sound (subs : List (List SlabAndRow × List SlabAndRow)) (pairs : List (Nat × Nat))
    (n : Nat) (c c' : Circuit) (h : rewire subs pairs n c = some c') (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) : c.Sat pubIo w := by
  unfold rewire at h
  by_cases hok : rewireOk subs pairs c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold rewireOk at hok
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsubs, _⟩, _⟩ := hok
    obtain ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩ := hs
    simp only [SlabCircuit.allAndRows, List.mem_append] at hrows
    have hpair : ∀ p ∈ pairs, w p.1 = w p.2 := by
      intro p hp'
      have := hrows _ (.inr (.inr (List.mem_map.2 ⟨p, hp', rfl⟩)))
      rw [Dsig.Compiler.SlabGadgets.eqLin_sat_iff, Dsig.Compiler.SlabGadgets.eval_word,
        Dsig.Compiler.SlabGadgets.eval_word] at this
      exact this
    have hσ : (fun i => w (portSrc pairs i)) = w := funext (portSrc_eq hpair)
    refine ⟨⟨hl, hp, fun r hr => ?_, hmul, hreads⟩, hcalls⟩
    simp only [SlabCircuit.allAndRows, List.mem_append] at hr
    rcases hr with hr | hr
    · exact hrows r (.inl hr)
    · by_cases hin : r ∈ subs.flatMap (·.1)
      · obtain ⟨s, hs, hrs⟩ := List.mem_flatMap.1 hin
        rw [← (hsubs s hs).1] at hrs
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hrs
        rw [renRow_sat, hσ]
        exact hrows r' (.inr (.inl (.inr (List.mem_flatMap.2 ⟨s, hs, hr'⟩))))
      · refine hrows r (.inr (.inl (.inl (List.mem_filter.2 ⟨hr, ?_⟩))))
        simpa [Std.HashSet.contains_ofList] using hin
  · simp [hok] at h

/-- **Rewiring is complete**: a satisfying witness of the original circuit, each port word given
its source's value, satisfies the rewired circuit on the same public words. Who discharges `h`:
the emitter, which writes the circuit `rewire` returns. -/
theorem rewire_complete (subs : List (List SlabAndRow × List SlabAndRow)) (pairs : List (Nat × Nat))
    (n : Nat) (c c' : Circuit) (h : rewire subs pairs n c = some c') (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : c'.Sat pubIo fun i => w (portSrc pairs i) := by
  have accepted := h
  unfold rewire at h
  by_cases hok : rewireOk subs pairs c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold rewireOk at hok
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
      Std.HashSet.contains_ofList, List.contains_iff_mem] at hok
    obtain ⟨⟨hsubs, hf⟩, _⟩ := hok
    obtain ⟨⟨hpubB, hrowB, hmulB, htabB, _⟩, hcallB⟩ := rewire_wf accepted
    obtain ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩ := hs
    have F1 : ∀ i, i < c.base.numWords → portSrc pairs i = i := by
      intro i hi
      unfold portSrc
      cases hfind : pairs.find? fun p => p.1 == i with
      | none => rfl
      | some q =>
        have hq := List.mem_of_find?_eq_some hfind
        have he : q.1 = i := by simpa using List.find?_some hfind
        have := (hf q hq).1.1
        omega
    have F1' : ∀ i, i < c.base.numWords → w (portSrc pairs i) = w i := fun i hi => by rw [F1 i hi]
    have hrowW : ∀ r : SlabAndRow, r.Bounded c.base.numWords → r.Sat w →
        r.Sat fun i => w (portSrc pairs i) :=
      fun r hb hsat => (row_sat_congr fun i hi => (F1' i (row_bounded_words hb i hi)).symm).1 hsat
    refine ⟨⟨hl, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro k hk hkw
      show w (portSrc pairs (c.base.pubIoWords[k]'hkw)) = _
      rw [F1' _ (hpubB _ (List.getElem_mem hkw))]
      exact hp k hk hkw
    · intro r hr
      simp only [SlabCircuit.allAndRows, List.mem_append] at hr hrows hrowB
      rcases hr with hr | (hr | hr) | hr
      · exact hrowW r (hrowB r (.inl hr)) (hrows r (.inl hr))
      · exact hrowW r (hrowB r (.inr (List.mem_filter.1 hr).1)) (hrows r (.inr (List.mem_filter.1 hr).1))
      · obtain ⟨s, hs, hr⟩ := List.mem_flatMap.1 hr
        have := hrows _ (.inr ((hsubs s hs).2 _ (by rw [← (hsubs s hs).1]; exact List.mem_map.2 ⟨r, hr, rfl⟩)))
        exact (renRow_sat _ r w).1 this
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
        rw [Dsig.Compiler.SlabGadgets.eqLin_sat_iff, Dsig.Compiler.SlabGadgets.eval_word,
          Dsig.Compiler.SlabGadgets.eval_word, F1 _ (hf q hq).1.2]
        unfold portSrc
        rw [(hf q hq).2]
    · intro r hr
      have hb := hmulB r hr
      refine (mul_sat_congr fun i hi => ?_).1 (hmul r hr)
      simp only [mulWords, List.mem_append] at hi
      rcases hi with ((hi | hi) | hi) | hi
      · exact (F1' i (bounded_words hb.1 i hi)).symm
      · exact (F1' i (bounded_words hb.2.1 i hi)).symm
      · exact (F1' i (bounded_words hb.2.2.1 i hi)).symm
      · exact (F1' i (bounded_words hb.2.2.2 i hi)).symm
    · intro rd hrd
      exact read_sat_below F1' (rewire_read_bounded accepted hrd) htabB (hreads rd hrd)
    · intro b hb f hf' r hr
      obtain ⟨_, _, hbd⟩ := hcallB b hb f hf'
      have e1 : (f.inWords r).map (fun i => w (portSrc pairs i)) = (f.inWords r).map w :=
        List.map_congr_left fun i hi => F1' i (hbd r hr i (List.mem_append.2 (.inl hi)))
      have e2 : (f.outWords r).map (fun i => w (portSrc pairs i)) = (f.outWords r).map w :=
        List.map_congr_left fun i hi => F1' i (hbd r hr i (List.mem_append.2 (.inr hi)))
      rw [e1, e2]
      exact hcalls b hb f hf' r hr
  · simp [hok] at h

/-! ## Moving words to slots -/

/-- What `relayout` checks: the circuit can be renamed, and `ρ'` undoes `ρ` on every word it
reads. -/
def relayoutOk (ρ ρ' : Nat → Nat) (c : Circuit) : Bool :=
  renameOk ρ c && c.readWords.all fun i => ρ' (ρ i) == i

/-- `Circuit.rename ρ n`, when `ρ'` undoes it on the words the circuit reads. -/
def relayout (ρ ρ' : Nat → Nat) (n : Nat) (c : Circuit) : Option Circuit :=
  if relayoutOk ρ ρ' c then some (c.rename ρ n) else none

/-- **A relayout is a backward simulation**: a satisfying witness `w` of the result gives the
satisfying witness `w ∘ ρ` of the circuit. Who discharges `h`: the emitter. -/
theorem relayout_sound (ρ ρ' : Nat → Nat) (n : Nat) (c c' : Circuit) (h : relayout ρ ρ' n c = some c')
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) :
    c.Sat pubIo fun i => w (ρ i) := by
  unfold relayout at h
  by_cases hok : relayoutOk ρ ρ' c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold relayoutOk at hok
    simp only [Bool.and_eq_true] at hok
    exact rename_sound ρ n c hok.1 pubIo w hs
  · simp [hok] at h

/-- **A relayout is complete**: a satisfying witness `w` of the circuit gives the satisfying
witness `w ∘ ρ'` of the result. Who discharges `h`: the emitter. -/
theorem relayout_complete (ρ ρ' : Nat → Nat) (n : Nat) (c c' : Circuit) (h : relayout ρ ρ' n c = some c')
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c.Sat pubIo w) :
    c'.Sat pubIo fun k => w (ρ' k) := by
  unfold relayout at h
  by_cases hok : relayoutOk ρ ρ' c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold relayoutOk at hok
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
    exact rename_complete ρ n c hok.1 pubIo w _ (fun i hi => congrArg w (hok.2 i hi)) hs
  · simp [hok] at h

/-! ## Lowering calls to a gadget's rows

The reverse of `lift`: `lower g c` replaces every call of `g`'s coprocessor (by tag) by a copy of
`g`'s rows at a fresh slot of `g.size` words of its own, its port offsets tied to the call's port
words by equality rows. `lower_sound`: a satisfying witness of the result satisfies `c`, on the
same words. `lower_complete`: a satisfying witness of `c`, each slot filled by the gadget's
`fill` (`lowerW`), satisfies the result. Both take the registry's word that a tag names one
relation (`hco`). -/

/-- The instances of the calls named `tag`, in order: their input and output words. -/
def callInsts (tag : String) (c : Circuit) : List (List Nat × List Nat) :=
  (c.calls.filter fun b => b.co.tag == tag).flatMap fun b => b.families.flatMap fun f =>
    (List.range f.count).map fun r => (f.inWords r, f.outWords r)

/-- Rows `w (base + offs[t]) = w ws[t]`. -/
def tieRows (base : Nat) (offs ws : List Nat) : List SlabAndRow :=
  (offs.zip ws).map fun p => SlabAndRow.eqLin (SlabLin.word (base + p.1)) (SlabLin.word p.2)

/-- What `lower` checks: the gadget's port offsets are distinct slot words outside its interior,
every instance has the gadget's port counts, and the circuit reads only its own words. -/
def lowerOk {co : Coprocessor} (g : Gadget co) (c : Circuit) : Bool :=
  decide (g.ins ++ g.outs).Nodup && (g.ins ++ g.outs).all (fun j => !g.interior j && decide (j < g.size)) &&
  (callInsts co.tag c).all (fun p => p.1.length == g.ins.length && p.2.length == g.outs.length) &&
  decide c.WF

/-- The rows of instance `q` at slot `n + q * g.size`. -/
def instRows {co : Coprocessor} (g : Gadget co) (n q : Nat) (p : List Nat × List Nat) : List SlabAndRow :=
  g.rows (n + q * g.size) ++ tieRows (n + q * g.size) g.ins p.1 ++ tieRows (n + q * g.size) g.outs p.2

def lower {co : Coprocessor} (g : Gadget co) (c : Circuit) : Option Circuit :=
  if lowerOk g c then
    let insts := callInsts co.tag c
    some { base := { c.base with
             numWords := c.base.numWords + insts.length * g.size
             andRows := c.base.andRows ++ (insts.mapIdx (instRows g c.base.numWords)).flatten },
           calls := c.calls.filter fun b => b.co.tag != co.tag }
  else none

theorem tie_map (w : Nat → BitVec 64) (b : Nat) : ∀ (offs ws : List Nat), offs.length = ws.length →
    (∀ r ∈ tieRows b offs ws, r.Sat w) → offs.map (fun j => w (b + j)) = ws.map w
  | [], [], _, _ => rfl
  | j :: offs, x :: ws, hl, h => by
    have h0 := h _ (List.mem_cons_self ..)
    rw [Dsig.Compiler.SlabGadgets.eqLin_sat_iff, Dsig.Compiler.SlabGadgets.eval_word,
      Dsig.Compiler.SlabGadgets.eval_word] at h0
    simp only [List.map_cons, h0, List.cons.injEq, true_and]
    exact tie_map w b offs ws (by simpa using hl) fun r hr => h r (List.mem_cons_of_mem _ hr)

theorem mem_callInsts {tag : String} {c : Circuit} {b : CallBlock} (hb : b ∈ c.calls) (ht : b.co.tag = tag)
    {f : Family} (hf : f ∈ b.families) {r : Nat} (hr : r < f.count) :
    (f.inWords r, f.outWords r) ∈ callInsts tag c :=
  List.mem_flatMap.2 ⟨b, List.mem_filter.2 ⟨hb, by simp [ht]⟩,
    List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩⟩

theorem callInsts_mem {tag : String} {c : Circuit} {p : List Nat × List Nat} (hp : p ∈ callInsts tag c) :
    ∃ b ∈ c.calls, b.co.tag = tag ∧ ∃ f ∈ b.families, ∃ r < f.count, p = (f.inWords r, f.outWords r) := by
  obtain ⟨b, hb, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨hb, ht⟩ := List.mem_filter.1 hb
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  exact ⟨b, hb, by simpa using ht, f, hf, r, List.mem_range.1 hr, rfl⟩

theorem instRows_mem {co : Coprocessor} {g : Gadget co} {n : Nat} {insts : List (List Nat × List Nat)}
    {q : Nat} (hq : q < insts.length) {r : SlabAndRow} (hr : r ∈ instRows g n q insts[q]) :
    r ∈ (insts.mapIdx (instRows g n)).flatten :=
  List.mem_flatten.2 ⟨_, List.mem_mapIdx.2 ⟨q, hq, rfl⟩, hr⟩

/-- **Lowering is a backward simulation on the same words.** Who discharges `h`: the emitter;
`hco`: the registry, under which a tag names one relation. -/
theorem lower_sound {co : Coprocessor} (g : Gadget co) (c c' : Circuit) (h : lower g c = some c')
    (hco : ∀ b ∈ c.calls, b.co.tag = co.tag → ∀ i o, co.Rel i o → b.co.Rel i o)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) : c.Sat pubIo w := by
  unfold lower at h
  by_cases hok : lowerOk g c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hok' := hok
    unfold lowerOk at hok'
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok'
    obtain ⟨⟨_, hlen⟩, _⟩ := hok'
    obtain ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩ := hs
    simp only [SlabCircuit.allAndRows, List.mem_append] at hrows
    refine ⟨⟨hl, hp, fun r hr => ?_, hmul, hreads⟩, fun b hb => ?_⟩
    · simp only [SlabCircuit.allAndRows, List.mem_append] at hr
      rcases hr with hr | hr
      · exact hrows r (.inl hr)
      · exact hrows r (.inr (.inl hr))
    · by_cases ht : b.co.tag = co.tag
      · intro f hf r hr
        have hmem := mem_callInsts hb ht hf hr
        obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem hmem
        have hin : ∀ x ∈ instRows g c.base.numWords q (callInsts co.tag c)[q], x.Sat w :=
          fun x hx => hrows x (.inr (.inr (instRows_mem hq hx)))
        rw [hqe] at hin
        simp only [instRows, List.mem_append] at hin
        have hrel := g.sound _ w fun x hx => hin x (.inl (.inl hx))
        obtain ⟨l1, l2⟩ := hlen _ hmem
        rw [tie_map w _ g.ins _ l1.symm fun x hx => hin x (.inl (.inr hx)),
          tie_map w _ g.outs _ l2.symm fun x hx => hin x (.inr hx)] at hrel
        exact hco b hb ht _ _ hrel
      · exact hcalls b (List.mem_filter.2 ⟨hb, by simp [ht]⟩)
  · simp [hok] at h

/-- The value slot word `j` of an instance with ports `p` takes: the port word it is tied to. -/
def slotVal {co : Coprocessor} (g : Gadget co) (p : List Nat × List Nat) (w : Nat → BitVec 64) (j : Nat) :
    BitVec 64 :=
  if j ∈ g.ins then w (p.1.getD (g.ins.idxOf j) 0)
  else if j ∈ g.outs then w (p.2.getD (g.outs.idxOf j) 0) else 0

/-- `w` with the slot at `b` holding its ports' values. -/
def portW {co : Coprocessor} (g : Gadget co) (p : List Nat × List Nat) (b : Nat) (w : Nat → BitVec 64)
    (i : Nat) : BitVec 64 :=
  if b ≤ i ∧ i < b + g.size then slotVal g p w (i - b) else w i

/-- The witness of a lowered circuit: slot `q` holds its ports' values and its interior as the
gadget fills it. -/
def lowerW {co : Coprocessor} (g : Gadget co) (n : Nat) (insts : List (List Nat × List Nat))
    (w : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  if n ≤ i ∧ i < n + insts.length * g.size then
    let q := (i - n) / g.size
    let j := (i - n) % g.size
    let b := n + q * g.size
    if g.interior j then g.fill (portW g (insts.getD q ([], [])) b w) b j
    else portW g (insts.getD q ([], [])) b w i
  else w i

theorem portW_in {co : Coprocessor} (g : Gadget co) (hnd : (g.ins ++ g.outs).Nodup)
    (hlt : ∀ j ∈ g.ins ++ g.outs, j < g.size) (p : List Nat × List Nat) (b : Nat) (w : Nat → BitVec 64)
    (t : Nat) (ht : t < g.ins.length) : portW g p b w (b + g.ins[t]) = w (p.1.getD t 0) := by
  have hj := hlt _ (List.mem_append.2 (.inl (List.getElem_mem ht)))
  simp only [portW, Nat.le_add_right, true_and, Nat.add_lt_add_iff_left, hj, ↓reduceIte,
    Nat.add_sub_cancel_left, slotVal, List.getElem_mem, (List.nodup_append.1 hnd).1.idxOf_getElem t ht]

theorem portW_out {co : Coprocessor} (g : Gadget co) (hnd : (g.ins ++ g.outs).Nodup)
    (hlt : ∀ j ∈ g.ins ++ g.outs, j < g.size) (p : List Nat × List Nat) (b : Nat) (w : Nat → BitVec 64)
    (t : Nat) (ht : t < g.outs.length) : portW g p b w (b + g.outs[t]) = w (p.2.getD t 0) := by
  obtain ⟨_, nd2, dis⟩ := List.nodup_append.1 hnd
  have hj := hlt _ (List.mem_append.2 (.inr (List.getElem_mem ht)))
  have hni : g.outs[t] ∉ g.ins := fun hm => dis _ hm _ (List.getElem_mem ht) rfl
  simp only [portW, Nat.le_add_right, true_and, Nat.add_lt_add_iff_left, hj, ↓reduceIte,
    Nat.add_sub_cancel_left, slotVal, hni, List.getElem_mem, nd2.idxOf_getElem t ht]

theorem portW_ports {co : Coprocessor} (g : Gadget co) (hnd : (g.ins ++ g.outs).Nodup)
    (hlt : ∀ j ∈ g.ins ++ g.outs, j < g.size) (p : List Nat × List Nat)
    (h1 : p.1.length = g.ins.length) (h2 : p.2.length = g.outs.length) (b : Nat) (w : Nat → BitVec 64) :
    g.ins.map (fun j => portW g p b w (b + j)) = p.1.map w ∧
      g.outs.map (fun j => portW g p b w (b + j)) = p.2.map w := by
  constructor
  · apply List.ext_getElem (by simp [h1])
    intro t ht1 _
    have ht : t < g.ins.length := by simpa using ht1
    simp only [List.getElem_map, portW_in g hnd hlt p b w t ht]
    simp [List.getD, List.getElem?_eq_getElem (show t < p.1.length by omega)]
  · apply List.ext_getElem (by simp [h2])
    intro t ht1 _
    have ht : t < g.outs.length := by simpa using ht1
    simp only [List.getElem_map, portW_out g hnd hlt p b w t ht]
    simp [List.getD, List.getElem?_eq_getElem (show t < p.2.length by omega)]

theorem slot_decode (n size q j : Nat) (hj : j < size) :
    (n + q * size + j - n) / size = q ∧ (n + q * size + j - n) % size = j := by
  have e : n + q * size + j - n = j + q * size := by omega
  rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hj]
  simp

/-- **Lowering is complete.** A satisfying witness of the circuit, each instance's slot filled
(`lowerW`), satisfies the lowered circuit. Who discharges `h`: the emitter; `hco`: the
registry, under which a tag names one relation. -/
theorem lower_complete {co : Coprocessor} (g : Gadget co) (c c' : Circuit) (h : lower g c = some c')
    (hco : ∀ b ∈ c.calls, b.co.tag = co.tag → ∀ i o, b.co.Rel i o → co.Rel i o)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c.Sat pubIo w) :
    c'.Sat pubIo (lowerW g c.base.numWords (callInsts co.tag c) w) := by
  unfold lower at h
  by_cases hok : lowerOk g c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold lowerOk at hok
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨hnd, hports⟩, hlen⟩, hwf⟩ := hok
    obtain ⟨⟨hpubB, hrowB, hmulB, htabB, hrdB⟩, hcallB⟩ := hwf
    obtain ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩ := hs
    have F1 : ∀ i, i < c.base.numWords → lowerW g c.base.numWords (callInsts co.tag c) w i = w i := by
      intro i hi
      simp only [lowerW]
      rw [ite_eq_right (by omega)]
    have hrowW : ∀ r : SlabAndRow, r.Bounded c.base.numWords → r.Sat w →
        r.Sat (lowerW g c.base.numWords (callInsts co.tag c) w) :=
      fun r hb hsat => (row_sat_congr fun i hi => (F1 i (row_bounded_words hb i hi)).symm).1 hsat
    -- every instance: the gadget's rows and its ties
    have hinst : ∀ q (hq : q < (callInsts co.tag c).length),
        ∀ r ∈ instRows g c.base.numWords q (callInsts co.tag c)[q],
          r.Sat (lowerW g c.base.numWords (callInsts co.tag c) w) := by
      intro q hq r hr
      have hlt : ∀ j ∈ g.ins ++ g.outs, j < g.size := fun j hj => (hports j hj).2
      have hpm : (callInsts co.tag c)[q] ∈ callInsts co.tag c := List.getElem_mem hq
      obtain ⟨b, hb, ht, f, hf, r0, hr0, hpe⟩ := callInsts_mem hpm
      obtain ⟨l1, l2⟩ := hlen _ hpm
      obtain ⟨_, _, hbd⟩ := hcallB b hb f hf
      have hport : ∀ i ∈ (callInsts co.tag c)[q].1 ++ (callInsts co.tag c)[q].2, i < c.base.numWords := by
        rw [hpe]; exact hbd r0 hr0
      have hrel : co.Rel ((callInsts co.tag c)[q].1.map w) ((callInsts co.tag c)[q].2.map w) := by
        rw [hpe]; exact hco b hb ht _ _ (hcalls b hb f hf r0 hr0)
      have hgd : (callInsts co.tag c).getD q ([], []) = (callInsts co.tag c)[q] := by
        simp [List.getD, List.getElem?_eq_getElem hq]
      -- the slot of instance `q`
      have hslot : ∀ j, j < g.size →
          lowerW g c.base.numWords (callInsts co.tag c) w (c.base.numWords + q * g.size + j) =
            if g.interior j then
              g.fill (portW g (callInsts co.tag c)[q] (c.base.numWords + q * g.size) w)
                (c.base.numWords + q * g.size) j
            else portW g (callInsts co.tag c)[q] (c.base.numWords + q * g.size) w
              (c.base.numWords + q * g.size + j) := by
        intro j hj
        obtain ⟨d1, d2⟩ := slot_decode c.base.numWords g.size q j hj
        have hin : c.base.numWords + q * g.size + j < c.base.numWords + (callInsts co.tag c).length * g.size := by
          have : (q + 1) * g.size ≤ (callInsts co.tag c).length * g.size := Nat.mul_le_mul_right _ hq
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        simp only [lowerW, d1, d2, hgd]
        rw [ite_eq_left ⟨by omega, hin⟩]
      obtain ⟨e1, e2⟩ := portW_ports g hnd hlt _ l1 l2 (c.base.numWords + q * g.size) w
      simp only [instRows, List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · exact g.complete _ _ _ (by rw [e1, e2]; exact hrel) hslot r hr
      · obtain ⟨t, ht', rfl⟩ := List.getElem_of_mem hr
        simp only [tieRows, List.length_map, List.length_zip] at ht'
        simp only [tieRows, List.getElem_map, List.getElem_zip]
        rw [Dsig.Compiler.SlabGadgets.eqLin_sat_iff, Dsig.Compiler.SlabGadgets.eval_word,
          Dsig.Compiler.SlabGadgets.eval_word]
        have htg : t < g.ins.length := by omega
        have hj := hlt _ (List.mem_append.2 (.inl (List.getElem_mem htg)))
        have hint : g.interior g.ins[t] = false := by
          simpa using (hports _ (List.mem_append.2 (.inl (List.getElem_mem htg)))).1
        rw [hslot _ hj, hint, ite_eq_right (by simp), portW_in g hnd hlt _ _ w t htg,
          F1 _ (hport _ (List.mem_append.2 (.inl (List.getElem_mem (by omega)))))]
        simp [List.getD, List.getElem?_eq_getElem (show t < (callInsts co.tag c)[q].1.length by omega)]
      · obtain ⟨t, ht', rfl⟩ := List.getElem_of_mem hr
        simp only [tieRows, List.length_map, List.length_zip] at ht'
        simp only [tieRows, List.getElem_map, List.getElem_zip]
        rw [Dsig.Compiler.SlabGadgets.eqLin_sat_iff, Dsig.Compiler.SlabGadgets.eval_word,
          Dsig.Compiler.SlabGadgets.eval_word]
        have htg : t < g.outs.length := by omega
        have hj := hlt _ (List.mem_append.2 (.inr (List.getElem_mem htg)))
        have hint : g.interior g.outs[t] = false := by
          simpa using (hports _ (List.mem_append.2 (.inr (List.getElem_mem htg)))).1
        rw [hslot _ hj, hint, ite_eq_right (by simp), portW_out g hnd hlt _ _ w t htg,
          F1 _ (hport _ (List.mem_append.2 (.inr (List.getElem_mem (by omega)))))]
        simp [List.getD, List.getElem?_eq_getElem (show t < (callInsts co.tag c)[q].2.length by omega)]
    refine ⟨⟨hl, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro k hk hkw
      show lowerW g c.base.numWords (callInsts co.tag c) w (c.base.pubIoWords[k]'hkw) = _
      rw [F1 _ (hpubB _ (List.getElem_mem hkw))]
      exact hp k hk hkw
    · intro r hr
      simp only [SlabCircuit.allAndRows, List.mem_append] at hr hrowB hrows
      rcases hr with hr | hr | hr
      · exact hrowW r (hrowB r (.inl hr)) (hrows r (.inl hr))
      · exact hrowW r (hrowB r (.inr hr)) (hrows r (.inr hr))
      · obtain ⟨_, hx, hr⟩ := List.mem_flatten.1 hr
        obtain ⟨q, hq, rfl⟩ := List.mem_mapIdx.1 hx
        exact hinst q hq r hr
    · intro r hr
      have hb := hmulB r hr
      refine (mul_sat_congr fun i hi => ?_).1 (hmul r hr)
      simp only [mulWords, List.mem_append] at hi
      rcases hi with ((hi | hi) | hi) | hi
      · exact (F1 i (bounded_words hb.1 i hi)).symm
      · exact (F1 i (bounded_words hb.2.1 i hi)).symm
      · exact (F1 i (bounded_words hb.2.2.1 i hi)).symm
      · exact (F1 i (bounded_words hb.2.2.2 i hi)).symm
    · intro rd hrd
      exact read_sat_below F1 (hrdB rd hrd) htabB (hreads rd hrd)
    · intro b hb f hf' r hr
      have hb' := (List.mem_filter.1 hb).1
      obtain ⟨_, _, hbd⟩ := hcallB b hb' f hf'
      have e1 : (f.inWords r).map (lowerW g c.base.numWords (callInsts co.tag c) w) = (f.inWords r).map w :=
        List.map_congr_left fun i hi => F1 i (hbd r hr i (List.mem_append.2 (.inl hi)))
      have e2 : (f.outWords r).map (lowerW g c.base.numWords (callInsts co.tag c) w) = (f.outWords r).map w :=
        List.map_congr_left fun i hi => F1 i (hbd r hr i (List.mem_append.2 (.inr hi)))
      rw [e1, e2]
      exact hcalls b hb' f hf' r hr
  · simp [hok] at h

/-! ## Circuits of AND rows and blocks

A cycle program is read from such a circuit (`Program::from_lean_slbc`). The passes above keep
the form, and for such a circuit `Sat` is its rows and its public words. -/

/-- No multiply rows, lookups or calls. -/
def Circuit.AndOnly (c : Circuit) : Prop :=
  c.base.mulRows = [] ∧ c.base.shoutReads = [] ∧ c.calls = [] ∧ ∀ b ∈ c.base.blocks, b.templateShoutReads = []

theorem Circuit.AndOnly.sat {c : Circuit} (hc : c.AndOnly) (w : Nat → BitVec 64)
    (h : ∀ r ∈ c.base.allAndRows, r.Sat w) : c.Sat (c.base.pubIoWords.map w) w := by
  obtain ⟨hmul, hrd, hcalls, hblk⟩ := hc
  refine ⟨⟨by simp, fun k hk hkw => by simp, h, by simp [hmul], fun rd hrd' => ?_⟩, by simp [hcalls]⟩
  simp only [SlabCircuit.allShoutReads, List.mem_append, List.mem_flatMap, hrd] at hrd'
  rcases hrd' with ⟨b, hb, hr⟩ | hr
  · rw [unrollReads_nil b (hblk b hb)] at hr; cases hr
  · cases hr

theorem formBlock_andOnly {b : UniformRowBlock} {c c' : Circuit} (h : formBlock b c = some c')
    (hc : c.AndOnly) : c'.AndOnly ∧ c'.base.pubIoWords = c.base.pubIoWords := by
  unfold formBlock at h
  split at h
  · rename_i hok
    cases h
    unfold formOk at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq,
      List.all_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem] at hok
    obtain ⟨hmul, hrd, hcalls, hblk⟩ := hc
    obtain ⟨⟨hcnt, _⟩, hsubR⟩ := hok
    have hun : b.unrollReads = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun rd hm => by simpa [hrd] using hsubR rd hm
    refine ⟨⟨hmul, by simp [hrd], hcalls, fun b' hb' => ?_⟩, rfl⟩
    rcases List.mem_cons.1 hb' with rfl | hb'
    · rcases hcnt with h0 | h0
      · exact h0
      · exact template_nil_of_unroll _ h0 hun
    · exact hblk b' hb'
  · cases h

theorem rewire_andOnly {subs : List (List SlabAndRow × List SlabAndRow)} {pairs : List (Nat × Nat)}
    {n : Nat} {c c' : Circuit} (h : rewire subs pairs n c = some c') (hc : c.AndOnly) :
    c'.AndOnly ∧ c'.base.pubIoWords = c.base.pubIoWords := by
  unfold rewire at h
  split at h
  · cases h
    exact ⟨hc, rfl⟩
  · cases h

theorem relayout_andOnly {ρ ρ' : Nat → Nat} {n : Nat} {c c' : Circuit} (h : relayout ρ ρ' n c = some c')
    (hc : c.AndOnly) : c'.AndOnly ∧ c'.base.pubIoWords = c.base.pubIoWords.map ρ := by
  unfold relayout at h
  split at h
  · cases h
    obtain ⟨hmul, hrd, hcalls, hblk⟩ := hc
    refine ⟨⟨by simp [Circuit.rename, hmul], by simp [Circuit.rename, hrd],
      by simp [Circuit.rename, hcalls], fun b hb => ?_⟩, rfl⟩
    simp [Circuit.rename] at hb
  · cases h

/-- The block whose instance 0 is `rows`: slot words `lo ≤ i < lo + size` move by `stride` per
instance and are word codes `i - lo`; every other word the rows read is shared, with a code
from `size` on. A proposal: `formBlock` checks it against the circuit. -/
def templateOf (rows : List SlabAndRow) (lo size stride count : Nat) : UniformRowBlock :=
  let shared := ((rows.flatMap rowWords).filter fun i => i < lo || lo + size ≤ i).eraseDups
  let code := fun i => if lo ≤ i ∧ i < lo + size then i - lo else size + shared.idxOf i
  { count
    idxBase := 0
    refs := ((List.range size).map fun j => BlockRef.affine (lo + j) stride) ++
      shared.map fun i => BlockRef.affine i 0
    templateAndRows := rows.map (renRow code) }

/-! ## Gathering the copies of a gadget into one block

`gather L subs pairs c`: the copies' rows `old` are rewired to rows `new` reading their own port
words (`rewire`), every word outside the copies is packed from word `0` in order, so the words
below the first copy keep their indices, each copy's region and ports move to slot `q` of
`2 ^ L.k` words from word `L.first` (`relayout` by `L.place`, undone by `L.unplace`), and the
copies become one block whose template is the first copy's `new` rows (`formBlock`). Every step is checked, so the layout and the rows may come from any search.
`gather_sound` and `gather_complete` compose the steps' theorems. -/

/-- Copy `q` writes the `size` words from `bases[q]` (ascending, disjoint) and reads its inputs
at the `ports` words from `portBase + ports * q`; slots are `2 ^ k` words from word `first`. -/
structure SlotLayout where
  bases : Array Nat
  size : Nat
  ports : Nat
  portBase : Nat
  k : Nat
  first : Nat

def SlotLayout.slot (L : SlotLayout) : Nat := 2 ^ L.k

def SlotLayout.slots (L : SlotLayout) : Nat := L.bases.size * L.slot

/-- The layout whose slots start at the first multiple of `2 ^ k` after the words of a circuit of
`numWords` words that are outside the copies. -/
def SlotLayout.packed (bases : Array Nat) (size ports portBase k numWords : Nat) : SlotLayout :=
  ⟨bases, size, ports, portBase, k, (numWords - size * bases.size + 2 ^ k - 1) / 2 ^ k * 2 ^ k⟩

/-- Region words below word `i`. -/
def SlotLayout.below (L : SlotLayout) (i : Nat) : Nat :=
  L.bases.foldl (fun acc b => acc + min (i - b) L.size) 0

/-- Where word `i` goes: a region word or a port word to its copy's slot, any other word below
the slots, in order. -/
def SlotLayout.place (L : SlotLayout) (i : Nat) : Nat :=
  match L.bases.findIdx? fun b => decide (b ≤ i ∧ i < b + L.size) with
  | some q => L.first + q * L.slot + (i - L.bases.getD q 0)
  | none =>
    if L.portBase ≤ i ∧ i < L.portBase + L.ports * L.bases.size then
      L.first + (i - L.portBase) / L.ports * L.slot + L.size + (i - L.portBase) % L.ports
    else i - L.below i

/-- Where word `k` came from. -/
def SlotLayout.unplace (L : SlotLayout) (k : Nat) : Nat :=
  if L.first ≤ k ∧ k < L.first + L.slots then
    let q := (k - L.first) / L.slot
    let o := (k - L.first) % L.slot
    if o < L.size then L.bases.getD q 0 + o else L.portBase + L.ports * q + (o - L.size)
  else L.bases.foldl (fun i b => if b ≤ i then i + L.size else i) k

/-- The circuit `rewire` then `relayout` give, before the block is formed. -/
def gatherLaid (L : SlotLayout) (subs : List (List SlabAndRow × List SlabAndRow))
    (pairs : List (Nat × Nat)) (c : Circuit) : Option Circuit :=
  (rewire subs pairs (L.portBase + L.ports * L.bases.size) c).bind fun c1 =>
    relayout L.place L.unplace (L.first + L.slots) c1

/-- The block: the first copy's `new` rows at slot 0, one instance per copy. -/
def gatherBlock (L : SlotLayout) (subs : List (List SlabAndRow × List SlabAndRow)) : UniformRowBlock :=
  templateOf ((subs.headD ([], [])).2.map (renRow L.place)) L.first (L.size + L.ports) L.slot L.bases.size

def gather (L : SlotLayout) (subs : List (List SlabAndRow × List SlabAndRow)) (pairs : List (Nat × Nat))
    (c : Circuit) : Option Circuit :=
  (gatherLaid L subs pairs c).bind (formBlock (gatherBlock L subs))

theorem gather_steps {L : SlotLayout} {subs : List (List SlabAndRow × List SlabAndRow)}
    {pairs : List (Nat × Nat)} {c c' : Circuit} (h : gather L subs pairs c = some c') :
    ∃ c1 c2, rewire subs pairs (L.portBase + L.ports * L.bases.size) c = some c1 ∧
      relayout L.place L.unplace (L.first + L.slots) c1 = some c2 ∧
      formBlock (gatherBlock L subs) c2 = some c' := by
  unfold gather gatherLaid at h
  obtain ⟨c2, h2, h3⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c1, h1, h2⟩ := Option.bind_eq_some_iff.1 h2
  exact ⟨c1, c2, h1, h2, h3⟩

/-- **Gathering is a backward simulation**: a satisfying witness of the gathered circuit, read
through `L.place`, satisfies the circuit. Who discharges `h`: the emitter. -/
theorem gather_sound {L : SlotLayout} {subs : List (List SlabAndRow × List SlabAndRow)}
    {pairs : List (Nat × Nat)} {c c' : Circuit} (h : gather L subs pairs c = some c')
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) :
    c.Sat pubIo fun i => w (L.place i) := by
  obtain ⟨c1, c2, h1, h2, h3⟩ := gather_steps h
  exact rewire_sound subs pairs _ c c1 h1 pubIo _
    (relayout_sound _ _ _ c1 c2 h2 pubIo w ((formBlock_sat _ c2 c' h3 pubIo w).1 hs))

/-- **Gathering is complete**: a satisfying witness of the circuit, each port given its source's
value and read through `L.unplace`, satisfies the gathered circuit. Who discharges `h`: the
emitter. -/
theorem gather_complete {L : SlotLayout} {subs : List (List SlabAndRow × List SlabAndRow)}
    {pairs : List (Nat × Nat)} {c c' : Circuit} (h : gather L subs pairs c = some c')
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c.Sat pubIo w) :
    c'.Sat pubIo fun k => w (portSrc pairs (L.unplace k)) := by
  obtain ⟨c1, c2, h1, h2, h3⟩ := gather_steps h
  exact (formBlock_sat _ c2 c' h3 pubIo _).2
    (relayout_complete _ _ _ c1 c2 h2 pubIo _ (rewire_complete subs pairs _ c c1 h1 pubIo w hs))

theorem gather_andOnly {L : SlotLayout} {subs : List (List SlabAndRow × List SlabAndRow)}
    {pairs : List (Nat × Nat)} {c c' : Circuit} (h : gather L subs pairs c = some c') (hc : c.AndOnly) :
    c'.AndOnly ∧ c'.base.pubIoWords = c.base.pubIoWords.map L.place := by
  obtain ⟨c1, c2, h1, h2, h3⟩ := gather_steps h
  obtain ⟨a1, p1⟩ := rewire_andOnly h1 hc
  obtain ⟨a2, p2⟩ := relayout_andOnly h2 a1
  obtain ⟨a3, p3⟩ := formBlock_andOnly h3 a2
  exact ⟨a3, by rw [p3, p2, p1]⟩

/-- The shape check for a cycle program, on the SLBC source representation.
The loaded system also refuses unused tables. Reject reads inside block templates
before unrolling, even for blocks of count zero. -/
def Circuit.checkAndOnly (c : Circuit) : Bool :=
  c.base.shoutTables.isEmpty && (c.base.mulRows.isEmpty && c.base.shoutReads.isEmpty &&
    c.calls.isEmpty && c.base.blocks.all (fun b => b.templateShoutReads.isEmpty))

theorem Circuit.checkAndOnly_iff (c : Circuit) :
    c.checkAndOnly = true ↔ c.base.shoutTables = [] ∧ c.AndOnly := by
  simp [checkAndOnly, AndOnly, List.all_eq_true, List.isEmpty_iff, and_assoc]

/-- The shape check is performed on the gathered program. Its registered AND
rows alone suffice to recover the original relation on the same public words. -/
theorem gather_sat_of_andRows {L : SlotLayout} {subs : List (List SlabAndRow × List SlabAndRow)}
    {pairs : List (Nat × Nat)} {c c' : Circuit} (h : gather L subs pairs c = some c')
    (hc : c'.checkAndOnly = true) (w : Nat → BitVec 64)
    (hs : ∀ r ∈ c'.base.allAndRows, r.Sat w) :
    c.Sat (c'.base.pubIoWords.map w) (fun i => w (L.place i)) :=
  gather_sound h _ w ((c'.checkAndOnly_iff.mp hc).2.sat w hs)

/-- Three copies of a two-row gadget at stride 4, reading one shared word, become one block,
and the row outside the gadget stays. -/
private def demoRows (base : Nat) : List SlabAndRow :=
  [⟨SlabLin.word base, SlabLin.word (base + 1), SlabLin.word (base + 2)⟩,
   SlabAndRow.eqLin (SlabLin.word (base + 3)) ((SlabLin.word (base + 2)).xor (SlabLin.word 0))]

private def demo : Circuit :=
  ⟨{ numWords := 16, pubIoWords := [0],
     andRows := demoRows 4 ++ [SlabAndRow.eqLin (SlabLin.word 1) (SlabLin.word 2)] ++
       demoRows 8 ++ demoRows 12 }, []⟩

#guard ((formBlock (templateOf (demoRows 4) 4 4 4 3) demo).map fun c =>
  (c.base.andRows.length, c.base.blocks.map fun b => (b.count, b.templateAndRows.length))) ==
    some (1, [(3, 2)])

#guard (formBlock (templateOf (demoRows 4) 4 4 4 4) demo).isNone

-- Copies whose second row reads the shared word 0 get a port word each (16, 17, 18) read in its
-- place, with `16 = 0`, `17 = 0`, `18 = 0`; a pair whose port is a word of the circuit is refused.
private def demoPorts : List (Nat × Nat) := [(16, 0), (17, 0), (18, 0)]

private def demoSubs : List (List SlabAndRow × List SlabAndRow) :=
  [4, 8, 12].zipWith (fun b p => (demoRows b,
    (demoRows b).map (renRow fun i => if i = 0 then p else i))) [16, 17, 18]

#guard (rewire demoSubs demoPorts 19 demo).isSome
#guard (rewire demoSubs [(3, 0), (17, 0), (18, 0)] 19 demo).isNone

-- The three copies gathered into slots of 8 words from word 8, after the 4 words outside the
-- copies: one block of three instances of two rows; the row outside the gadget and the three port
-- rows stay.
#guard ((gather (.packed #[4, 8, 12] 4 1 16 3 16) demoSubs demoPorts demo).map fun c =>
  (c.base.numWords, c.base.andRows.length, c.base.blocks.map fun b => (b.count, b.templateAndRows.length))) ==
    some (32, 4, [(3, 2)])

end Dsig.Compiler.SlabCall

#assert_std_axioms Dsig.Compiler.SlabCall.formBlock_sat Dsig.Compiler.SlabCall.rewire_sound
  Dsig.Compiler.SlabCall.rewire_complete Dsig.Compiler.SlabCall.relayout_sound
  Dsig.Compiler.SlabCall.relayout_complete Dsig.Compiler.SlabCall.gather_sound
  Dsig.Compiler.SlabCall.gather_complete Dsig.Compiler.SlabCall.lower_sound
  Dsig.Compiler.SlabCall.lower_complete
