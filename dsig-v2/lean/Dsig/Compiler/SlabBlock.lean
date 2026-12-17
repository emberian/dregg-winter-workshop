import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabGadgets
import Std.Data.HashSet
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabBlock` — repeated rows become one uniform block

A front end that calls one gadget `n` times writes its rows `n` times. `formBlock b c` replaces
the rows of `c` that are the instances of the block `b` by `b` itself: the template is written
once, whatever `n` is. It checks that every instance row of `b` is a row of `c` (`formOk`), so
`b` may come from any search; a block whose instances are not rows of the circuit is refused.

`formBlock_sat`: the circuit with the block has the same satisfying witnesses as the circuit it
came from, on the same words. No word moves and none is added, so a front end's theorem, its
public words and its run order stand as they are.

`templateOf rows lo size stride count` proposes the block whose instance 0 is `rows`: the words
`lo ≤ i < lo + size` are the instance's slot and move by `stride` per instance; any other word
the rows read is shared by all instances. `formBlock` decides whether the proposal is right.

A block is a word region over lanes (`SlabPiece.blockRegion`) when its stride is a power of two;
`Circuit.rename` (`SlabCall.rename_sound`, `rename_complete`) moves a circuit's words to such a
layout before the block is formed.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

deriving instance Hashable for SlabShiftOp, SlabLin, SlabAndRow

/-- What `formBlock` checks: the block has no lookup reads and each of its instance rows is a
row of the circuit. -/
def formOk (b : UniformRowBlock) (c : Circuit) : Bool :=
  let rows : Std.HashSet SlabAndRow := Std.HashSet.ofList c.base.andRows
  b.templateShoutReads.isEmpty && b.unrollAnd.all rows.contains

/-- Replace the instance rows of `b` in `c` by the block `b`. -/
def formBlock (b : UniformRowBlock) (c : Circuit) : Option Circuit :=
  if formOk b c then
    let inst : Std.HashSet SlabAndRow := Std.HashSet.ofList b.unrollAnd
    some { c with base := { c.base with
      andRows := c.base.andRows.filter fun r => !inst.contains r
      blocks := b :: c.base.blocks } }
  else none

theorem unrollReads_nil (b : UniformRowBlock) (h : b.templateShoutReads = []) :
    b.unrollReads = [] := by
  unfold UniformRowBlock.unrollReads
  rw [h]
  simp

/-- **A circuit with a formed block has the same satisfying witnesses.** Who discharges `h`:
the emitter, which writes the circuit `formBlock` returns. -/
theorem formBlock_sat (b : UniformRowBlock) (c c' : Circuit) (h : formBlock b c = some c')
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : c'.Sat pubIo w ↔ c.Sat pubIo w := by
  unfold formBlock at h
  by_cases hok : formOk b c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold formOk at hok
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Std.HashSet.contains_ofList,
      List.contains_iff_mem] at hok
    obtain ⟨hrd, hsub⟩ := hok
    unfold Circuit.Sat SlabCircuit.Sat
    simp only [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, List.flatMap_cons,
      unrollReads_nil b hrd, List.nil_append, List.mem_append, List.mem_filter,
      Bool.not_eq_true', Std.HashSet.contains_ofList]
    constructor
    · rintro ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩
      refine ⟨⟨hl, hp, fun r hr => ?_, hmul, hreads⟩, hcalls⟩
      rcases hr with hr | hr
      · exact hrows r (.inl (.inr hr))
      · by_cases hin : r ∈ b.unrollAnd
        · exact hrows r (.inl (.inl hin))
        · exact hrows r (.inr ⟨hr, by simpa using hin⟩)
    · rintro ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩
      refine ⟨⟨hl, hp, fun r hr => ?_, hmul, hreads⟩, hcalls⟩
      rcases hr with (hr | hr) | hr
      · exact hrows r (.inr (hsub r hr))
      · exact hrows r (.inl hr)
      · exact hrows r (.inr hr.1)
  · simp [hok] at h

/-- A front end's theorem about a circuit holds of the circuit with the block. -/
theorem formBlock_carries (b : UniformRowBlock) (c c' : Circuit) (h : formBlock b c = some c')
    (pubIo : List (BitVec 64)) (Spec : Prop) (hspec : ∀ w, c.Sat pubIo w → Spec)
    (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) : Spec :=
  hspec w ((formBlock_sat b c c' h pubIo w).1 hs)

/-! ## Giving an instance its own port words

The copies of a gadget are instances of one template only if each reads its inputs at the same
place in its slot. A front end that hands every copy the words of its caller does not lay them
out so. `reroute ρ sel pairs c` makes the rows selected by `sel` (by index) read word `ρ i` in
place of word `i`, and adds for each `(y, x)` of `pairs` the row `y = x`; it checks that every
word a selected row reads is fixed by `ρ` or sent to its pair (`rerouteOk`). With `y` a fresh
word of the instance's slot, the selected rows then read only slot words. The result has
`max numWords n` words, so `n` makes room for the fresh words. -/

/-- What `reroute` checks: each word `i` a selected row reads has `ρ i = i` or `(ρ i, i)` a pair. -/
def rerouteOk (ρ : Nat → Nat) (sel : Nat → Bool) (pairs : List (Nat × Nat)) (c : Circuit) : Bool :=
  let ps : Std.HashSet (Nat × Nat) := Std.HashSet.ofList pairs
  (c.base.andRows.mapIdx fun i r =>
    !sel i || (rowWords r).all fun j => ρ j == j || ps.contains (ρ j, j)).all id

def reroute (ρ : Nat → Nat) (sel : Nat → Bool) (pairs : List (Nat × Nat)) (n : Nat) (c : Circuit) :
    Option Circuit :=
  if rerouteOk ρ sel pairs c then
    some { c with base := { c.base with
      numWords := Nat.max c.base.numWords n
      andRows := (c.base.andRows.mapIdx fun i r => if sel i then renRow ρ r else r) ++
        pairs.map fun p => SlabAndRow.eqLin (SlabLin.word p.1) (SlabLin.word p.2) } }
  else none

/-- **Rerouting is a backward simulation on the same words**: a satisfying witness of the
rerouted circuit satisfies the original. Who discharges `h`: the emitter, which writes the
circuit `reroute` returns. -/
theorem reroute_sound (ρ : Nat → Nat) (sel : Nat → Bool) (pairs : List (Nat × Nat))
    (n : Nat) (c c' : Circuit) (h : reroute ρ sel pairs n c = some c') (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) : c.Sat pubIo w := by
  unfold reroute at h
  by_cases hok : rerouteOk ρ sel pairs c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold rerouteOk at hok
    simp only [List.all_eq_true, id] at hok
    obtain ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩ := hs
    refine ⟨⟨hl, hp, fun r hr => ?_, hmul, hreads⟩, hcalls⟩
    simp only [SlabCircuit.allAndRows, List.mem_append] at hr hrows
    rcases hr with hr | hr
    · exact hrows r (.inl hr)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      have hrow := hrows _ (.inr (.inl (List.mem_mapIdx.2 ⟨i, hi, rfl⟩)))
      have hchk := hok _ (List.mem_mapIdx.2 ⟨i, hi, rfl⟩)
      by_cases hsel : sel i = true
      · simp only [hsel, ↓reduceIte] at hrow
        simp only [hsel, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
          beq_iff_eq, Std.HashSet.contains_ofList, List.contains_iff_mem] at hchk
        rw [renRow_sat] at hrow
        refine (row_sat_congr fun j hj => ?_).1 hrow
        rcases hchk j hj with e | e
        · rw [e]
        · have := hrows _ (.inr (.inr (List.mem_map.2 ⟨_, e, rfl⟩)))
          rw [Dsig.Compiler.SlabGadgets.eqLin_sat_iff, Dsig.Compiler.SlabGadgets.eval_word,
            Dsig.Compiler.SlabGadgets.eval_word] at this
          exact this
      · simp only [hsel, Bool.false_eq_true, ↓reduceIte] at hrow
        exact hrow
  · simp [hok] at h

/-! ### The witness of a rerouted circuit

`reroute_sound` is the direction a front end's theorem needs. The other direction: a witness of
the original circuit, with each fresh word `y` holding the value of its source `x`
(`rerouteW`), satisfies the rerouted circuit, when the pairs are fresh (`rerouteFresh`: `y` is
no word of the original circuit, `x` is one, and `y` has one source) and the original circuit
reads only its own words (`Circuit.WF`, decidable). -/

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

/-- The witness of a rerouted circuit: the fresh word of each pair holds its source's value. -/
def rerouteW (pairs : List (Nat × Nat)) (w : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  match pairs.find? fun p => p.1 == i with
  | some p => w p.2
  | none => w i

/-- Each pair `(y, x)` has `y` no word of the circuit, `x` one of its words, and is the first
pair at `y`. -/
def rerouteFresh (pairs : List (Nat × Nat)) (c : Circuit) : Bool :=
  pairs.all fun p => decide (c.base.numWords ≤ p.1) && decide (p.2 < c.base.numWords) &&
    (pairs.find? fun q => q.1 == p.1) == some p

/-- **Rerouting is complete.** A satisfying witness of the original circuit, with each fresh
word holding its source's value, satisfies the rerouted circuit on the same public words. Who
discharges each hypothesis: `h` and `hf`, the emitter, which writes the rerouted circuit only
when both checks pass; `hwf`, the emitter by `decide`, or the front end's own theorem. -/
theorem reroute_complete (ρ : Nat → Nat) (sel : Nat → Bool) (pairs : List (Nat × Nat))
    (n : Nat) (c c' : Circuit) (h : reroute ρ sel pairs n c = some c')
    (hf : rerouteFresh pairs c = true) (hwf : c.WF) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : c'.Sat pubIo (rerouteW pairs w) := by
  unfold reroute at h
  by_cases hok : rerouteOk ρ sel pairs c = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    unfold rerouteOk at hok
    simp only [List.all_eq_true, id] at hok
    unfold rerouteFresh at hf
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨⟨hpubB, hrowB, hmulB, htabB, hrdB⟩, hcallB⟩ := hwf
    obtain ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩ := hs
    have F1 : ∀ i, i < c.base.numWords → rerouteW pairs w i = w i := by
      intro i hi
      unfold rerouteW
      cases hfind : pairs.find? fun p => p.1 == i with
      | none => rfl
      | some q =>
        have hq := List.mem_of_find?_eq_some hfind
        have he : q.1 = i := by simpa using List.find?_some hfind
        have := (hf q hq).1.1
        omega
    have F2 : ∀ q ∈ pairs, rerouteW pairs w q.1 = w q.2 := by
      intro q hq
      unfold rerouteW
      rw [(hf q hq).2]
    have hrowW : ∀ r : SlabAndRow, r.Bounded c.base.numWords → r.Sat w → r.Sat (rerouteW pairs w) :=
      fun r hb hsat => (row_sat_congr fun i hi => (F1 i (row_bounded_words hb i hi)).symm).1 hsat
    refine ⟨⟨hl, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro k hk hkw
      rw [F1 _ (hpubB _ (List.getElem_mem hkw))]
      exact hp k hk hkw
    · intro r hr
      simp only [SlabCircuit.allAndRows, List.mem_append] at hr hrows hrowB
      rcases hr with hr | hr | hr
      · exact hrowW r (hrowB r (.inl hr)) (hrows r (.inl hr))
      · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hr
        have hmem : c.base.andRows[i] ∈ c.base.andRows := List.getElem_mem hi
        have hb := hrowB _ (.inr hmem)
        have hsat := hrows _ (.inr hmem)
        have hchk := hok _ (List.mem_mapIdx.2 ⟨i, hi, rfl⟩)
        by_cases hsel : sel i = true
        · simp only [hsel, ↓reduceIte]
          simp only [hsel, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
            beq_iff_eq, Std.HashSet.contains_ofList, List.contains_iff_mem] at hchk
          rw [renRow_sat]
          refine (row_sat_congr fun j hj => ?_).1 hsat
          rcases hchk j hj with e | e
          · rw [e, F1 j (row_bounded_words hb j hj)]
          · exact (F2 _ e).symm
        · simp only [hsel, Bool.false_eq_true, ↓reduceIte]
          exact hrowW _ hb hsat
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
        rw [Dsig.Compiler.SlabGadgets.eqLin_sat_iff, Dsig.Compiler.SlabGadgets.eval_word,
          Dsig.Compiler.SlabGadgets.eval_word, F2 q hq, F1 _ (hf q hq).1.2]
    · intro r hr
      have hb := hmulB r hr
      refine (mul_sat_congr fun i hi => ?_).1 (hmul r hr)
      simp only [List.mem_append] at hi
      rcases hi with ((hi | hi) | hi) | hi
      · exact (F1 i (bounded_words hb.1 i hi)).symm
      · exact (F1 i (bounded_words hb.2.1 i hi)).symm
      · exact (F1 i (bounded_words hb.2.2.1 i hi)).symm
      · exact (F1 i (bounded_words hb.2.2.2 i hi)).symm
    · intro rd hrd
      exact read_sat_below F1 (hrdB rd hrd) htabB (hreads rd hrd)
    · intro b hb f hf' r hr
      obtain ⟨_, _, hbd⟩ := hcallB b hb f hf'
      have e1 : (f.inWords r).map (rerouteW pairs w) = (f.inWords r).map w :=
        List.map_congr_left fun i hi => F1 i (hbd r hr i (List.mem_append.2 (.inl hi)))
      have e2 : (f.outWords r).map (rerouteW pairs w) = (f.outWords r).map w :=
        List.map_congr_left fun i hi => F1 i (hbd r hr i (List.mem_append.2 (.inr hi)))
      rw [e1, e2]
      exact hcalls b hb f hf' r hr
  · simp [hok] at h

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

-- The first copy reads the shared word 0 through a fresh word 16: the checks of
-- `reroute_complete` pass, and a pair at a word the circuit already has is refused.
#guard decide demo.WF && rerouteFresh [(16, 0)] demo &&
  (reroute (fun i => if i = 0 then 16 else i) (fun i => i == 1) [(16, 0)] 17 demo).isSome

#guard !rerouteFresh [(3, 0)] demo

end Dsig.Compiler.SlabCall

#assert_std_axioms Dsig.Compiler.SlabCall.formBlock_sat Dsig.Compiler.SlabCall.reroute_sound
  Dsig.Compiler.SlabCall.reroute_complete
