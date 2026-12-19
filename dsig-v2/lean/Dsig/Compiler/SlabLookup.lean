import Dsig.Compiler.SlabBlock
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabLookup` — passes over lookup reads

A lookup read (`ShoutReadRow`) costs its prover a one-hot query over the table and its verifier a
share of the lookup argument (`dsig_slab::pointer_link`); a table read by any read is committed as
an arena of `2 ^ addrBits * tupleWords` words. A read whose answer is known without a lookup is
cheaper as AND rows, which commit nothing new: `eqLin` rows have a zero `a` and `b` side. These
passes find such reads. Each is a total function on circuits with a theorem that the result has
exactly the satisfying witnesses of its input, on the same words, so a front end's theorem, its
public words and its run order stand as they are.

* `wireConst c`: a read whose address has no witness term (a constant) is the rows
  `vals[j] = entry a j`, where the entry is the table's constant for a public table and the
  slice word `off + a * tupleWords + j` for a witness slice. A static link: the address is
  known when the circuit is written. `wireConst_sat`.
* `mergeReads c`: two reads of one table at the same address (the same linear form) with the
  same number of values read the same entry, so every read after the first of its address is
  the rows `vals[j] = first.vals[j]`. Repeated reads of an immutable table, merged.
  `mergeReads_sat`.
* `wireIndex c`: in a block, a template read of a witness slice at the instance index (or at a
  constant) reads in instance `r` the entry `e + r * s`, whose words are affine in `r`: the read
  is template rows over new word codes. The next-lane link of a chain, or one record read by
  every instance, with no lookup. `wireIndex_sat`.

`wireConst` and `mergeReads` act on the flat reads, `wireIndex` on the blocks' template
reads. A table no read reads any more is still declared; the interpreter commits an arena only
for a table some read reads (`dsig_slab::slab_circuit`, one indexed `PointerLinkCo` per table read).
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets (eqLin_sat_iff eval_word eval_const)

set_option autoImplicit false

/-! ## Reads at constant addresses -/

/-- Component `j` of entry `a` of `d` as a linear form: a constant of a public table, a word of a
witness slice. -/
def entryLin (d : ShoutTableDecl) (a j : Nat) : SlabLin :=
  match d.source with
  | .publicTable rows => SlabLin.const ((rows.getD a []).getD j 0#64)
  | .witnessSlice off => SlabLin.word (off + a * d.tupleWords + j)

theorem entryLin_eval (d : ShoutTableDecl) (a j : Nat) (w : Nat → BitVec 64) :
    (entryLin d a j).eval w = d.entryWord w a j := by
  obtain ⟨ab, tw, src⟩ := d
  cases src with
  | publicTable rows => rfl
  | witnessSlice off => exact eval_word w _

/-- A linear form without witness terms is its constant. -/
theorem eval_nil {l : SlabLin} (h : l.terms = []) (w : Nat → BitVec 64) : l.eval w = l.constWord := by
  obtain ⟨k, ts⟩ := l
  subst h
  rfl

/-- The rows a read at a constant address becomes, when its table exists, it reads every
component and the address is in range. -/
def constRows (tables : List ShoutTableDecl) (rd : ShoutReadRow) : Option (List SlabAndRow) :=
  if rd.addr.terms.isEmpty then
    match tables[rd.tableId]? with
    | some d =>
      if rd.vals.length = d.tupleWords ∧ rd.addr.constWord.toNat < 2 ^ d.addrBits then
        some (rd.vals.mapIdx fun j v => SlabAndRow.eqLin v (entryLin d rd.addr.constWord.toNat j))
      else none
    | none => none
  else none

/-- **A read at a constant address is its rows.** -/
theorem constRows_sat {tables : List ShoutTableDecl} {rd : ShoutReadRow} {rows : List SlabAndRow}
    (h : constRows tables rd = some rows) (w : Nat → BitVec 64) :
    rd.Sat tables w ↔ ∀ r ∈ rows, r.Sat w := by
  unfold constRows at h
  by_cases ht : rd.addr.terms.isEmpty = true
  · simp only [ht, ↓reduceIte] at h
    have hnil : rd.addr.terms = [] := List.isEmpty_iff.1 ht
    have ea := eval_nil hnil w
    cases hd : tables[rd.tableId]? with
    | none => simp [hd] at h
    | some d =>
      simp only [hd] at h
      by_cases hc : rd.vals.length = d.tupleWords ∧ rd.addr.constWord.toNat < 2 ^ d.addrBits
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h
        subst h
        constructor
        · rintro ⟨d', hd', _, _, hv⟩
          rw [hd] at hd'
          cases hd'
          intro r hr
          obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hr
          rw [eqLin_sat_iff, entryLin_eval, hv j hj, ea]
        · intro hr
          refine ⟨d, hd, hc.1, by rw [ea]; exact hc.2, fun j hj => ?_⟩
          have := hr _ (List.mem_mapIdx.2 ⟨j, hj, rfl⟩)
          rw [eqLin_sat_iff, entryLin_eval, ← ea] at this
          exact this
      · simp [hc] at h
  · simp [ht] at h

/-- Every read at a constant address that `constRows` takes becomes its rows; the others stay. -/
def wireConst (c : Circuit) : Circuit :=
  let tables := c.base.shoutTables
  { c with base := { c.base with
      andRows := c.base.andRows ++ c.base.shoutReads.flatMap fun rd => (constRows tables rd).getD []
      shoutReads := c.base.shoutReads.filter fun rd => (constRows tables rd).isNone } }

/-- **Wiring the constant reads keeps the satisfying witnesses**: the circuit `wireConst c` and
`c` have the same satisfying witnesses for every statement. -/
theorem wireConst_sat (c : Circuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    (wireConst c).Sat pubIo w ↔ c.Sat pubIo w := by
  unfold wireConst Circuit.Sat SlabCircuit.Sat
  simp only [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, List.mem_append, List.mem_flatMap,
    List.mem_filter]
  constructor
  · rintro ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩
    refine ⟨⟨hl, hp, fun r hr => hrows r (hr.elim Or.inl fun h => Or.inr (Or.inl h)), hmul, fun rd hrd => ?_⟩, hcalls⟩
    rcases hrd with hrd | hrd
    · exact hreads rd (.inl hrd)
    · cases hk : constRows c.base.shoutTables rd with
      | none => exact hreads rd (.inr ⟨hrd, by simp [hk]⟩)
      | some rows =>
        refine (constRows_sat hk w).2 fun r hr => hrows r (.inr (.inr ⟨rd, hrd, ?_⟩))
        simp [hk, hr]
  · rintro ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩
    refine ⟨⟨hl, hp, fun r hr => ?_, hmul, fun rd hrd => ?_⟩, hcalls⟩
    · rcases hr with hr | hr | ⟨rd, hrd, hr⟩
      · exact hrows r (.inl hr)
      · exact hrows r (.inr hr)
      · cases hk : constRows c.base.shoutTables rd with
        | none => simp [hk] at hr
        | some rows =>
          simp only [hk, Option.getD_some] at hr
          exact (constRows_sat hk w).1 (hreads rd (.inr hrd)) r hr
    · rcases hrd with hrd | hrd
      · exact hreads rd (.inl hrd)
      · exact hreads rd (.inr hrd.1)

/-- A front end's theorem about `c` holds of `wireConst c`. -/
theorem wireConst_carries (c : Circuit) (pubIo : List (BitVec 64)) (Spec : Prop)
    (hspec : ∀ w, c.Sat pubIo w → Spec) (w : Nat → BitVec 64) (hs : (wireConst c).Sat pubIo w) :
    Spec :=
  hspec w ((wireConst_sat c pubIo w).1 hs)

/-! ## Repeated reads -/

/-- Reads with one key read one entry: the table, the address form and the number of values. -/
def readKey (rd : ShoutReadRow) : Nat × SlabLin × Nat := (rd.tableId, rd.addr, rd.vals.length)

/-- The first read of `reads` with the key of `rd` (`rd` itself when there is none). -/
def firstRead (reads : List ShoutReadRow) (rd : ShoutReadRow) : ShoutReadRow :=
  (reads.find? fun r => readKey r == readKey rd).getD rd

/-- Rows `vals[j] = first.vals[j]` of a read that is not the first of its key. -/
def mergeRows (reads : List ShoutReadRow) (rd : ShoutReadRow) : List SlabAndRow :=
  let f := firstRead reads rd
  if f == rd then [] else (rd.vals.zip f.vals).map fun p => SlabAndRow.eqLin p.1 p.2

/-- Every read that is not the first of its key becomes rows equating its values with the first's;
the first reads stay, once each. -/
def mergeReads (c : Circuit) : Circuit :=
  let reads := c.base.shoutReads
  { c with base := { c.base with
      andRows := c.base.andRows ++ reads.flatMap (mergeRows reads)
      shoutReads := (reads.filter fun rd => firstRead reads rd == rd).eraseDups } }

theorem firstRead_mem {reads : List ShoutReadRow} {rd : ShoutReadRow} (h : rd ∈ reads) :
    firstRead reads rd ∈ reads ∧ readKey (firstRead reads rd) = readKey rd := by
  unfold firstRead
  cases hf : reads.find? fun r => readKey r == readKey rd with
  | none =>
    have hs : (reads.find? fun r => readKey r == readKey rd).isSome :=
      List.find?_isSome.2 ⟨rd, h, by simp⟩
    simp [hf] at hs
  | some f =>
    simp only [Option.getD_some]
    exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

theorem firstRead_first {reads : List ShoutReadRow} {rd : ShoutReadRow} (h : rd ∈ reads) :
    firstRead reads (firstRead reads rd) = firstRead reads rd := by
  have hk := (firstRead_mem h).2
  unfold firstRead at hk ⊢
  rw [hk]
  cases List.find? (fun r => readKey r == readKey rd) reads <;> rfl

/-- Two reads of one key whose values hold the same entry. -/
theorem read_vals_eq {tables : List ShoutTableDecl} {r s : ShoutReadRow} (hk : readKey r = readKey s)
    {w : Nat → BitVec 64} (hr : r.Sat tables w) (hs : s.Sat tables w) (j : Nat)
    (hj : j < r.vals.length) (hj' : j < s.vals.length) : (r.vals[j]).eval w = (s.vals[j]).eval w := by
  simp only [readKey, Prod.mk.injEq] at hk
  obtain ⟨ht, ha, _⟩ := hk
  obtain ⟨d, hd, _, _, hv⟩ := hr
  obtain ⟨d', hd', _, _, hv'⟩ := hs
  rw [ht, hd'] at hd
  cases hd
  rw [hv j hj, hv' j hj', ha]

/-- A read whose values equal, one by one, those of a satisfied read of its key is satisfied. -/
theorem read_of_vals {tables : List ShoutTableDecl} {r s : ShoutReadRow} (hk : readKey r = readKey s)
    {w : Nat → BitVec 64} (hs : s.Sat tables w)
    (hv : ∀ j (hj : j < r.vals.length) (hj' : j < s.vals.length), (r.vals[j]).eval w = (s.vals[j]).eval w) :
    r.Sat tables w := by
  simp only [readKey, Prod.mk.injEq] at hk
  obtain ⟨ht, ha, hl⟩ := hk
  obtain ⟨d, hd, hlen, haddr, hvs⟩ := hs
  refine ⟨d, by rw [ht]; exact hd, by rw [hl]; exact hlen, by rw [ha]; exact haddr, fun j hj => ?_⟩
  rw [hv j hj (by omega), hvs j (by omega), ha]

theorem mergeRows_sat_iff {reads : List ShoutReadRow} {rd : ShoutReadRow} (h : rd ∈ reads)
    (w : Nat → BitVec 64) :
    (∀ x ∈ mergeRows reads rd, x.Sat w) ↔
      ∀ j (hj : j < rd.vals.length) (hj' : j < (firstRead reads rd).vals.length),
        (rd.vals[j]).eval w = ((firstRead reads rd).vals[j]).eval w := by
  have hl : rd.vals.length = (firstRead reads rd).vals.length := by
    have := (firstRead_mem h).2
    simp only [readKey, Prod.mk.injEq] at this
    exact this.2.2.symm
  unfold mergeRows
  by_cases he : (firstRead reads rd == rd) = true
  · have he' : firstRead reads rd = rd := by simpa using he
    simp only [he, ↓reduceIte, List.not_mem_nil, false_imp_iff, implies_true, true_iff]
    intro j _ _
    simp only [he']
  · simp only [he, Bool.false_eq_true, ↓reduceIte, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro hx j hj hj'
      have := hx (rd.vals[j], (firstRead reads rd).vals[j])
        (List.mem_iff_getElem.2 ⟨j, by rw [List.length_zip]; exact Nat.lt_min.2 ⟨hj, hj'⟩, by simp⟩)
      exact (eqLin_sat_iff w _ _).1 this
    · intro hx p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
      simp only [List.length_zip, Nat.lt_min] at hj
      simp only [List.getElem_zip]
      exact (eqLin_sat_iff w _ _).2 (hx j hj.1 hj.2)

/-- **Merging repeated reads keeps the satisfying witnesses.** -/
theorem mergeReads_sat (c : Circuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    (mergeReads c).Sat pubIo w ↔ c.Sat pubIo w := by
  unfold mergeReads Circuit.Sat SlabCircuit.Sat
  simp only [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, List.mem_append, List.mem_flatMap,
    List.mem_eraseDups, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩
    refine ⟨⟨hl, hp, fun r hr => hrows r (hr.elim Or.inl fun h => Or.inr (Or.inl h)), hmul, fun rd hrd => ?_⟩, hcalls⟩
    rcases hrd with hrd | hrd
    · exact hreads rd (.inl hrd)
    · have hf := firstRead_mem hrd
      have hfs : (firstRead c.base.shoutReads rd).Sat c.base.shoutTables w :=
        hreads _ (.inr ⟨hf.1, firstRead_first hrd⟩)
      exact read_of_vals hf.2.symm hfs
        ((mergeRows_sat_iff hrd w).1 fun x hx => hrows x (.inr (.inr ⟨rd, hrd, hx⟩)))
  · rintro ⟨⟨hl, hp, hrows, hmul, hreads⟩, hcalls⟩
    refine ⟨⟨hl, hp, fun r hr => ?_, hmul, fun rd hrd => ?_⟩, hcalls⟩
    · rcases hr with hr | hr | ⟨rd, hrd, hr⟩
      · exact hrows r (.inl hr)
      · exact hrows r (.inr hr)
      · have hf := firstRead_mem hrd
        refine (mergeRows_sat_iff hrd w).2 (fun j hj hj' => ?_) r hr
        exact read_vals_eq hf.2.symm (hreads rd (.inr hrd)) (hreads _ (.inr hf.1)) j hj hj'
    · rcases hrd with hrd | hrd
      · exact hreads rd (.inl hrd)
      · exact hreads rd (.inr hrd.1)

theorem mergeReads_carries (c : Circuit) (pubIo : List (BitVec 64)) (Spec : Prop)
    (hspec : ∀ w, c.Sat pubIo w → Spec) (w : Nat → BitVec 64) (hs : (mergeReads c).Sat pubIo w) :
    Spec :=
  hspec w ((mergeReads_sat c pubIo w).1 hs)

/-! ## Template reads at an entry the instance fixes: lane-adjacent and broadcast links

In a block, a template read whose address is the instance index (`BlockRef.index`), or a
constant, reads in instance `r` the entry `e + r * s` (`s = 1`, or `s = 0`). Of a witness slice
that entry's words are `off + (e + r * s) * tupleWords + j`: affine in `r`. So the read is the
template rows `vals[j] = word (L + j)` over new word codes `L + j` that name
`.affine (off + e * tupleWords + j) (s * tupleWords)`. With the slice laid out so that entry
`idxBase + r` is the record of the instance after `r`, this is the next-lane link of a chain;
with `s = 0`, a read of one fixed record by every instance. Neither needs a lookup.
`wireBlock_sat`, `wireIndex_sat`. -/

/-- The codes a block's template names. -/
def tmplCodes (b : UniformRowBlock) : List Nat :=
  b.templateAndRows.flatMap rowWords ++ b.templateShoutReads.flatMap readWordsOf

/-- Where a template read reads when it reads a witness slice at an entry the instance fixes:
`(off, tw, e, s)`, entry `e + r * s` in instance `r`. -/
def staticSlice (b : UniformRowBlock) (tables : List ShoutTableDecl) (rd : ShoutReadRow) :
    Option (Nat × Nat × Nat × Nat) :=
  match tables[rd.tableId]? with
  | some ⟨ab, tw, .witnessSlice off⟩ =>
    if rd.vals.length = tw then
      match rd.addr.terms with
      | [] =>
        if rd.addr.constWord.toNat < 2 ^ ab then some (off, tw, rd.addr.constWord.toNat, 0) else none
      | [(k, .id)] =>
        if rd.addr.constWord = 0#64 ∧ b.refs[k]? = some .index ∧ b.idxBase + b.count ≤ 2 ^ ab ∧
            ab ≤ 64 then some (off, tw, b.idxBase, 1) else none
      | _ => none
    else none
  | _ => none

theorem eval_single {l : SlabLin} {k : Nat} (h0 : l.constWord = 0#64) (ht : l.terms = [(k, .id)])
    (v : Nat → BitVec 64) : l.eval v = v k := by
  obtain ⟨c, ts⟩ := l
  simp only at h0 ht
  subst h0 ht
  exact eval_word v k

theorem staticSlice_spec {b : UniformRowBlock} {tables : List ShoutTableDecl} {rd : ShoutReadRow}
    {off tw e s : Nat} (h : staticSlice b tables rd = some (off, tw, e, s)) :
    ∃ ab, tables[rd.tableId]? = some ⟨ab, tw, .witnessSlice off⟩ ∧ rd.vals.length = tw ∧
      ∀ r, r < b.count → ∀ w : Nat → BitVec 64,
        (rd.addr.eval (b.view r w)).toNat = e + r * s ∧ e + r * s < 2 ^ ab := by
  unfold staticSlice at h
  split at h
  · rename_i ab tw' off' hd
    by_cases hl : rd.vals.length = tw'
    · rw [ite_eq_left hl] at h
      split at h
      · rename_i hts
        by_cases hc : rd.addr.constWord.toNat < 2 ^ ab
        · rw [ite_eq_left hc] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨ab, hd, hl, fun r _ w => ?_⟩
          rw [eval_nil hts]
          simpa using hc
        · rw [ite_eq_right hc] at h
          cases h
      · rename_i k hts
        by_cases hc : rd.addr.constWord = 0#64 ∧ b.refs[k]? = some .index ∧
            b.idxBase + b.count ≤ 2 ^ ab ∧ ab ≤ 64
        · rw [ite_eq_left hc] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨ab, hd, hl, fun r hr w => ?_⟩
          obtain ⟨h0, hk, hcnt, hab⟩ := hc
          rw [eval_single h0 hts]
          simp only [UniformRowBlock.view, hk, BlockRef.value]
          have h64 : 2 ^ ab ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hab
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [ite_eq_right hc] at h
          cases h
      · cases h
    · rw [ite_eq_right hl] at h
      cases h
  · cases h

/-- The block with read `rd` replaced by rows over new codes naming its entry's words. -/
def wired (b : UniformRowBlock) (rd : ShoutReadRow) (off tw e s : Nat) : UniformRowBlock :=
  { b with
    refs := b.refs ++ (List.range tw).map fun j => BlockRef.affine (off + e * tw + j) (s * tw)
    templateAndRows := b.templateAndRows ++
      rd.vals.mapIdx fun j v => SlabAndRow.eqLin v (SlabLin.word (b.refs.length + j))
    templateShoutReads := b.templateShoutReads.erase rd }

theorem wired_view_old (b : UniformRowBlock) (rd : ShoutReadRow) (off tw e s r : Nat)
    (w : Nat → BitVec 64) {i : Nat} (hi : i < b.refs.length) :
    (wired b rd off tw e s).view r w i = b.view r w i := by
  simp only [UniformRowBlock.view, wired, List.getElem?_append_left hi]

theorem wired_view_new (b : UniformRowBlock) (rd : ShoutReadRow) (off tw e s r : Nat)
    (w : Nat → BitVec 64) {j : Nat} (hj : j < tw) :
    (wired b rd off tw e s).view r w (b.refs.length + j) = w (off + (e + r * s) * tw + j) := by
  simp only [UniformRowBlock.view, wired]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map,
    List.getElem?_range hj]
  simp only [Option.map_some, BlockRef.value]
  congr 1
  rw [Nat.add_mul, Nat.mul_assoc]
  ac_rfl

/-- A read has the same truth under two instance views that agree on the codes it names. -/
theorem satIn_congr {tables : List ShoutTableDecl} {rd : ShoutReadRow} {v v' w : Nat → BitVec 64}
    (h : ∀ i ∈ readWordsOf rd, v' i = v i) : rd.SatIn tables v' w ↔ rd.SatIn tables v w := by
  have ea : rd.addr.eval v' = rd.addr.eval v := eval_congr fun i hi => h i (memL hi)
  have ev : ∀ j (hj : j < rd.vals.length), (rd.vals[j]).eval v' = (rd.vals[j]).eval v :=
    fun j hj => eval_congr fun i hi => h i (memR (List.mem_flatMap.2 ⟨_, List.getElem_mem hj, hi⟩))
  unfold ShoutReadRow.SatIn
  constructor
  · rintro ⟨d, hd, hl, ha, hv⟩
    exact ⟨d, hd, hl, by rwa [← ea], fun j hj => by rw [← ev j hj, hv j hj, ea]⟩
  · rintro ⟨d, hd, hl, ha, hv⟩
    exact ⟨d, hd, hl, by rwa [ea], fun j hj => by rw [ev j hj, hv j hj, ea]⟩

/-- **Replacing a read at a fixed entry by its rows keeps the block's satisfying witnesses**,
when the template names only codes of its references and `rd` is one of its reads. -/
theorem wired_sat {tables : List ShoutTableDecl} {b : UniformRowBlock} {rd : ShoutReadRow}
    {off tw e s : Nat} (hs : staticSlice b tables rd = some (off, tw, e, s))
    (hcodes : ∀ i ∈ tmplCodes b, i < b.refs.length) (hrd : rd ∈ b.templateShoutReads)
    (w : Nat → BitVec 64) : (wired b rd off tw e s).Sat tables w ↔ b.Sat tables w := by
  obtain ⟨ab, hd, hl, haddr⟩ := staticSlice_spec hs
  have key : ∀ r, r < b.count → (rd.SatIn tables (b.view r w) w ↔
      ∀ j (hj : j < rd.vals.length), (rd.vals[j]).eval (b.view r w) = w (off + (e + r * s) * tw + j)) := by
    intro r hr
    obtain ⟨ha1, ha2⟩ := haddr r hr w
    constructor
    · rintro ⟨d, hd', _, _, hv⟩ j hj
      rw [hd] at hd'
      cases hd'
      rw [hv j hj, ha1]
      rfl
    · intro hv
      refine ⟨_, hd, hl, by rw [ha1]; exact ha2, fun j hj => ?_⟩
      rw [hv j hj, ha1]
      rfl
  have rowsOld : ∀ r, ∀ row ∈ b.templateAndRows,
      (row.Sat ((wired b rd off tw e s).view r w) ↔ row.Sat (b.view r w)) := fun r row hrow =>
    row_sat_congr fun i hi =>
      wired_view_old b rd off tw e s r w (hcodes i (memL (List.mem_flatMap.2 ⟨row, hrow, hi⟩)))
  have readsOld : ∀ r, ∀ x ∈ b.templateShoutReads,
      (x.SatIn tables ((wired b rd off tw e s).view r w) w ↔ x.SatIn tables (b.view r w) w) :=
    fun r x hx => satIn_congr fun i hi =>
      wired_view_old b rd off tw e s r w (hcodes i (memR (List.mem_flatMap.2 ⟨x, hx, hi⟩)))
  have valsOld : ∀ r j (hj : j < rd.vals.length),
      (rd.vals[j]).eval ((wired b rd off tw e s).view r w) = (rd.vals[j]).eval (b.view r w) :=
    fun r j hj => eval_congr fun i hi => wired_view_old b rd off tw e s r w
      (hcodes i (memR (List.mem_flatMap.2 ⟨rd, hrd,
        memR (List.mem_flatMap.2 ⟨_, List.getElem_mem hj, hi⟩)⟩)))
  have newRows : ∀ r, (∀ x ∈ rd.vals.mapIdx (fun j v => SlabAndRow.eqLin v (SlabLin.word (b.refs.length + j))),
      x.Sat ((wired b rd off tw e s).view r w)) ↔
      ∀ j (hj : j < rd.vals.length), (rd.vals[j]).eval (b.view r w) = w (off + (e + r * s) * tw + j) := by
    intro r
    constructor
    · intro hx j hj
      have := hx _ (List.mem_mapIdx.2 ⟨j, hj, rfl⟩)
      rw [eqLin_sat_iff, eval_word, wired_view_new b rd off tw e s r w (by omega), valsOld r j hj] at this
      exact this
    · intro hv x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hx
      rw [eqLin_sat_iff, eval_word, wired_view_new b rd off tw e s r w (by omega), valsOld r j hj]
      exact hv j hj
  unfold UniformRowBlock.Sat
  constructor
  · intro h' r hr
    obtain ⟨hrows, hreads⟩ := h' r hr
    refine ⟨fun row hrow => (rowsOld r row hrow).1 (hrows row (List.mem_append.2 (.inl hrow))),
      fun x hx => ?_⟩
    by_cases hxr : x = rd
    · subst hxr
      exact (key r hr).2 ((newRows r).1 fun y hy => hrows y (List.mem_append.2 (.inr hy)))
    · exact (readsOld r x hx).1 (hreads x ((List.mem_erase_of_ne hxr).2 hx))
  · intro h' r hr
    obtain ⟨hrows, hreads⟩ := h' r hr
    refine ⟨fun row hrow => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.1 hrow with hrow | hrow
      · exact (rowsOld r row hrow).2 (hrows row hrow)
      · exact (newRows r).2 ((key r hr).1 (hreads rd hrd)) row hrow
    · have hx' := List.mem_of_mem_erase hx
      exact (readsOld r x hx').2 (hreads x hx')

/-- Read `rd` of `b` as rows, when it reads a fixed entry of a witness slice. -/
def wireOne (tables : List ShoutTableDecl) (b : UniformRowBlock) (rd : ShoutReadRow) :
    Option UniformRowBlock :=
  match staticSlice b tables rd with
  | some (off, tw, e, s) =>
    if (tmplCodes b).all (· < b.refs.length) && b.templateShoutReads.contains rd then
      some (wired b rd off tw e s)
    else none
  | none => none

theorem wireOne_sat {tables : List ShoutTableDecl} {b b' : UniformRowBlock} {rd : ShoutReadRow}
    (h : wireOne tables b rd = some b') (w : Nat → BitVec 64) : b'.Sat tables w ↔ b.Sat tables w := by
  unfold wireOne at h
  cases hs : staticSlice b tables rd with
  | none => simp [hs] at h
  | some q =>
    obtain ⟨off, tw, e, s⟩ := q
    simp only [hs] at h
    by_cases hok : ((tmplCodes b).all (· < b.refs.length) && b.templateShoutReads.contains rd) = true
    · rw [ite_eq_left hok] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
        decide_eq_true_eq] at hok
      exact wired_sat hs hok.1 hok.2 w
    · rw [ite_eq_right hok] at h
      cases h

/-- Every template read of `b` at a fixed entry of a witness slice, in order, as rows. -/
def wireBlock (tables : List ShoutTableDecl) (b : UniformRowBlock) : UniformRowBlock :=
  b.templateShoutReads.foldl (fun acc rd => (wireOne tables acc rd).getD acc) b

theorem wireBlock_sat (tables : List ShoutTableDecl) (b : UniformRowBlock) (w : Nat → BitVec 64) :
    (wireBlock tables b).Sat tables w ↔ b.Sat tables w := by
  unfold wireBlock
  suffices ∀ (l : List ShoutReadRow) (acc : UniformRowBlock),
      (l.foldl (fun acc rd => (wireOne tables acc rd).getD acc) acc).Sat tables w ↔ acc.Sat tables w from
    this _ _
  intro l
  induction l with
  | nil => intro acc; exact Iff.rfl
  | cons rd l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    cases h : wireOne tables acc rd with
    | none => exact Iff.rfl
    | some b' => exact wireOne_sat h w

/-- Every block's template reads at fixed entries of witness slices as rows. -/
def wireIndex (c : Circuit) : Circuit :=
  { c with base := { c.base with blocks := c.base.blocks.map (wireBlock c.base.shoutTables) } }

/-- **Wiring the fixed-entry template reads keeps the satisfying witnesses.** -/
theorem wireIndex_sat (c : Circuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    (wireIndex c).Sat pubIo w ↔ c.Sat pubIo w := by
  unfold wireIndex Circuit.Sat
  rw [Dsig.Compiler.SlabGadgets.sat_iff_blocks, Dsig.Compiler.SlabGadgets.sat_iff_blocks]
  simp only [List.forall_mem_map, wireBlock_sat]

theorem wireIndex_carries (c : Circuit) (pubIo : List (BitVec 64)) (Spec : Prop)
    (hspec : ∀ w, c.Sat pubIo w → Spec) (w : Nat → BitVec 64) (hs : (wireIndex c).Sat pubIo w) :
    Spec :=
  hspec w ((wireIndex_sat c pubIo w).1 hs)

/-! ## Examples

A byte table read three times: at a constant address, at word `0`, and again at word `0`. The
first read becomes one row, the third one row against the second; one read is left. -/

private def bytes : ShoutTableDecl := ⟨8, 1, .publicTable ((List.range 256).map fun i => [BitVec.ofNat 64 i])⟩

private def demo : Circuit :=
  ⟨{ numWords := 4, pubIoWords := [], andRows := [], shoutTables := [bytes]
     shoutReads := [⟨0, SlabLin.const 7#64, [SlabLin.word 1]⟩, ⟨0, SlabLin.word 0, [SlabLin.word 2]⟩,
       ⟨0, SlabLin.word 0, [SlabLin.word 3]⟩] }, []⟩

#guard ((mergeReads (wireConst demo)).cost.andRows, (mergeReads (wireConst demo)).cost.reads) == (2, 1)
#guard (demo.cost.andRows, demo.cost.reads) == (0, 3)

-- A chain of four instances: instance `r` holds word `8 + r` and reads, at its index `1 + r`, the
-- word of the instance after it (entry `j` of the slice at word 8 is word `8 + j`). The read
-- becomes one template row over a new code naming word `9 + r`.
private def chain : Circuit :=
  ⟨{ numWords := 16, pubIoWords := [], andRows := [], shoutTables := [⟨3, 1, .witnessSlice 8⟩]
     blocks := [{ count := 4, idxBase := 1, refs := [.affine 8 1, .index], templateAndRows := []
                  templateShoutReads := [⟨0, SlabLin.word 1, [SlabLin.word 0]⟩] }] }, []⟩

#guard (chain.cost.reads, chain.cost.andRows) == (4, 0)
#guard ((wireIndex chain).cost.reads, (wireIndex chain).cost.andRows) == (0, 4)
#guard (wireIndex chain).base.blocks.map (·.refs) == [[.affine 8 1, .index, .affine 9 1]]

end Dsig.Compiler.SlabCall

#assert_std_axioms Dsig.Compiler.SlabCall.wireConst_sat Dsig.Compiler.SlabCall.mergeReads_sat
  Dsig.Compiler.SlabCall.wireIndex_sat
