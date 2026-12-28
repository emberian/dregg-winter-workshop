-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.KernelBountyImproveDecode

/-!
# What the term walker checks on decoded kernel frames

The region theorem specializes to actual successful region 3 records.
The scan and kept-row rules are for the fragments called from regions 4 and 5.
The remaining table checks and the improvement entry require separate proofs.
-/

namespace PanZk.Zkvm.KernelBountyLeg
open SemVmRegionsEmit SemVmRefine SemDsl SemBookWP SemVmState
open SolanaSquared.Book
open SolanaSquared.MosaicLeg (Wire)

set_option autoImplicit false
/-- Project the recursive region in any book containing this walker at
index 3. For other regions, retain the actual source and its input arity. -/
private theorem project_walk (book : SemBook) (walk : SemM Wire)
    (ids : ∀ s ∈ book.srcs, s.regionId < 2 ^ 64)
    (unique : ∀ s ∈ book.srcs, s.regionId = 3 → s = SemM.regionCF 3 "term_walk" 1 11 walk)
    {mem : Heap} {sponge : SpongeRel} {r : SRec}
    (region : ∀ K : BookContracts book, K 3 = walkC → RegionSatisfiesContract book sponge K (SemM.regionC 3 "term_walk" 1 11 walk))
    (run : BookSem book mem sponge r) (entry : r.region = 3#64) (ok : r.status = 0#64) :
    walkC mem r.arg0 r.arg1 r.carry r.ret := by
  let K : BookContracts book := fun i => if i = 3 then walkC else
    fun _ _ _ cs _ => ∃ src ∈ book.srcs, src.regionId = i ∧ cs.length = src.ncarry
  have regions : ∀ s ∈ book.srcs, RegionSatisfiesContract book sponge K s := by
    intro s hs
    by_cases e : s.regionId = 3
    · rw [unique s hs e, ← SemM.regionC_eq_regionCF]
      exact region K rfl
    intro mem a b f cs rs len _ _
    simp only [K, e, ↓reduceIte]
    exact ⟨s, hs, rfl, len⟩
  have h := prove_sembook_all_records book ids sponge K regions mem r run ok
  rw [entry] at h
  exact h

/-- The identifiers are independent of the (much larger) bodies of the
entry and the other loops. -/
private theorem walk_manifest (a b c walk d e f : SemM Wire) :
    let srcs := [
      SemM.regionCF 0 "ssq_kernel_improve" 1 8 a,
      SemM.regionCF 1 "perm12" 1 25 b,
      SemM.regionCF 2 "sponge12" 1 25 c,
      SemM.regionCF 3 "term_walk" 1 11 walk,
      SemM.regionCF 4 "linear_loop" 1 9 d,
      SemM.regionCF 5 "constraint_loop" 1 5 e,
      SemM.regionCF 6 "factor_loop" 1 1 f]
    (∀ s ∈ srcs, s.regionId < 2 ^ 64) ∧
    (∀ s ∈ srcs, s.regionId = 3 → s = SemM.regionCF 3 "term_walk" 1 11 walk) := by
  dsimp only
  simp only [List.mem_cons, List.not_mem_nil, or_false, SemM.regionCF]
  constructor
  · rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> dsimp only <;> decide
  · rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl) h <;> dsimp only at h <;> first | omega | rfl

/-- Successful term-walk records in the actual seven-region book satisfy
all four mode implications, without assuming a contract for the tail. -/
theorem improve_walk {mem : Heap} {sponge : SpongeRel} {r : SRec}
    (run : BookSem improveBook mem sponge r) (entry : r.region = 3#64) (ok : r.status = 0#64) :
    walkC mem r.arg0 r.arg1 r.carry r.ret :=
  let h := walk_manifest improveEntry perm12 sponge12 termWalk linearLoop constraintLoop factorLoop
  project_walk improveBook termWalk h.1 h.2 (@termWalk_region improveBook sponge) run entry ok

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCircuit.Slbc
open Dsig.Compiler.SlabCall (Circuit renLin renRow linWords rowWords)
open Dsig.Compiler.SlabSupercompileTables (Tables Plain RowTag Back)
open MlDsaBook (vs w64_add)

variable {m : Heap} {p q : Nat} {base a b : Word}

/-- The shift network's two words also have a direct description at a
bounded byte address. This needs no hypothesis about a decoder. -/
theorem reads_of_heap (m : Heap) (p : Nat) (small : p < 2^60) :
    Reads m (w64 p) (wordOf m 0 p) (wordOf m 0 (p+8)) := by
  intro j hj i hi
  have h := framed_at m (p := 0) (a := p) (by omega) (8*j+i)
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [ite_eq_left rfl, wordOf_bytes _ _ _ _ hi, Nat.mul_zero, Nat.zero_add]
  · rw [ite_eq_right (by decide), wordOf_bytes _ _ _ _ hi, Nat.add_assoc, Nat.mul_one]

/-- Every nonempty successful remap record actually looked up the first
pair of terms and the old word's entry. -/
theorem first_match {sponge : SpongeRel} {r : SRec}
    (run : BookSem improveBook m sponge r) (entry : r.region = 3#64) (ok : r.status = 0#64)
    (mode : r.carry.getD 0 0#64 = 3#64) (more : 0 < r.arg1.toNat) :
    ∃ x y u v, Reads m r.arg0 x y ∧ Reads m (r.carry.getD 1 0#64) u v ∧
      Matches m (r.carry.getD 2 0#64) x y u v := by
  have h := (improve_walk run entry ok).1 mode
  generalize r.arg1.toNat = n at h more
  cases n with
  | zero => omega
  | succ n =>
    cases h with
    | cons read new check _ => exact ⟨_,_,_,_,read,new,check⟩

/-- The caller checks equality of the two constants and the two u32
counts. Its arguments to region 3 then give the complete form relation. -/
theorem remap_of_record {sponge : SpongeRel} {r : SRec}
    (run : BookSem improveBook m sponge r) (entry : r.region = 3#64) (ok : r.status = 0#64)
    (bp : p < 2^60) (bq : q < 2^60)
    (constant : wordOf m 0 p = wordOf m 0 q)
    (count : idxOf (wordOf m 0 (q+8)) = idxOf (wordOf m 0 (p+8)))
    (addr : r.arg0 = w64 p + 12#64) (len : r.arg1 = idxOf (wordOf m 0 (p+8)))
    (mode : r.carry.getD 0 0#64 = 3#64) (next : r.carry.getD 1 0#64 = w64 q + 12#64) :
    FormRemap m (w64 p) (w64 q) (r.carry.getD 2 0#64) (spineWord m r.ret 0) (spineWord m r.ret 1) := by
  have h := (improve_walk run entry ok).1 mode
  rw [addr, len, next] at h
  have new := reads_of_heap m q bq
  rw [← constant] at new
  exact ⟨_, _, _, reads_of_heap m p bp, new, count, h⟩

/-- Decoding the form and scanning it in mode 0 bounds every word
used by the table proof and yields the address of the next form. -/
theorem scan_from_record {sponge : SpongeRel} {r : SRec} {l : SlabLin}
    (run : BookSem improveBook m sponge r) (entry : r.region = 3#64) (ok : r.status = 0#64)
    (fit : l.FitsU32) (bytes : AtBytes m p (linBytes l)) (bp : p + (linBytes l).length < 2^60)
    (addr : r.arg0 = w64 p + 12#64) (len : r.arg1 = idxOf (wordOf m 0 (p+8)))
    (mode : r.carry.getD 0 0#64 = 0#64) :
    (∀ i ∈ linWords l, i < (r.carry.getD 1 0#64).toNat) ∧
    spineWord m r.ret 0 = w64 (p + (linBytes l).length) ∧
    spineWord m r.ret 1 = r.carry.getD 4 0#64 + w64 (Dsig.Compiler.SlabSupercompile.shifted l) := by
  have h := (improve_walk run entry ok).2.1 mode
  obtain ⟨_, n, ts, size⟩ := form_header bytes fit bp (reads_of_heap m p (by omega))
  rw [addr, show 12#64 = w64 12 from rfl, ← w64_add, len, n] at h
  obtain ⟨bounded, ends, shifts⟩ := scan_bounds fit.2 ts (size ▸ bp) h
  rw [size] at ends
  refine ⟨?_, ends, shifts⟩
  intro i hi
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
  exact bounded t ht

/-- The actual caller in linearLoop. A successful scan returns the end
cursor, the cost contribution used by costOf, and the form's node count. -/
theorem scanOneForm_bwp {book : SemBook} {K : BookContracts book} (h₃ : K 3 = walkC)
    {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {on : Bool} {n : Nat} {es : ESt}
    {x bound : Wire} (bx : x.id < n) (bb : bound.id < n)
    {l : SlabLin} (fit : l.FitsU32) (bytes : AtBytes m p (linBytes l))
    (small : p + (linBytes l).length < 2^60) (vx : V x.id = w64 p) :
    SemBWP m sponge (ContractCallOk K m) V g on n es (scanOneForm x bound) (fun o k _ =>
      n ≤ k ∧ o.1.id < k ∧ o.2.1.id < k ∧ o.2.2.id < k ∧
      (on = true → (∀ i ∈ linWords l, i < (V bound.id).toNat) ∧
        V o.1.id = w64 (p + (linBytes l).length) ∧
        V o.2.1.id = w64 (Dsig.Compiler.SlabSupercompile.shifted l) ∧
        V o.2.2.id = w64 (l.terms.length + 1))) := by
  obtain ⟨_, size, body, finish⟩ := form_header bytes fit small (reads_of_heap m p (by omega))
  unfold scanOneForm
  refine SemBWP.step (P := fun v k _ => n ≤ k ∧ v.id < k ∧ (on = true → (V v.id).toNat = l.terms.length)) ?_ ?_
  · unfold u32At lit
    refine (wordAt_bwp 8 bx).step ?_
    intro w _ _ _ ⟨_, bw, h⟩
    mstep mask hm
    refine (SemBWP.of_semWP (wp_andW (by widx) (by widx))).weaken ?_
    intro v _ _ _ ⟨_, bv, _, hv⟩
    refine ⟨by omega, bv, fun active => ?_⟩
    have e : V w.id = wordOf m 0 (p+8) := by
      apply word_ext
      intro i hi
      have atp := framed_at m (p := 0) (a := p+8) (by omega) i
      rw [Nat.mul_zero, Nat.zero_add] at atp
      rw [h active i hi, vx, ← w64_add, atp, wordOf_bytes _ _ _ _ hi]
    rw [hv, hm, e]
    exact size
  intro count _ _ _ ⟨_, bc, hc⟩
  dsimp only [lit, plus]
  mstep z hz
  mstep id3 h3
  mstep start hstart
  refine (bwp_callW (by widx) (by widx) (by widx) ?_).step ?_
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with e|e|e|e|e|e|e|e|e|e|e <;> subst i <;> widx
  intro ptr _ _ _ ⟨_, bptr, hcall, _⟩
  refine (unpack_bwp 2 bptr).step ?_
  intro ws _ _ _ ⟨_, bw, len, hw⟩
  match ws, len with
  | [a,b], _ =>
    mstep nodes hn
    refine .pure fun _ _ _ => ⟨by omega, Nat.lt_of_lt_of_le (bw a (by simp)) (by omega),
      Nat.lt_of_lt_of_le (bw b (by simp)) (by omega), by widx, fun active => ?_⟩
    have call := hcall active rfl
    rw [h3] at call
    have c : walkC m _ _ _ _ := h₃ ▸ call
    have walk := c.2.1 hz
    have e : (V count.id).toNat = l.terms.length := hc active
    have ea : V a.id = spineWord m (V ptr.id) 0 := hw active 0 (by decide)
    have eb : V b.id = spineWord m (V ptr.id) 1 := hw active 1 (by decide)
    simp only [vs, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      e, hz, hstart, vx, ← w64_add, ← ea, ← eb] at walk
    obtain ⟨boundAll, last, shifted⟩ := scan_bounds fit.2 body (finish ▸ small) walk
    rw [finish] at last
    rw [show w64 0 = 0#64 by rfl, BitVec.zero_add] at shifted
    refine ⟨?_, last, shifted, ?_⟩
    · intro i hi
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
      exact boundAll t ht
    · rw [hn, ← e, w64_add, show ∀ z : Word, w64 z.toNat = z by simp [w64]]

/-- Region 5 mode 1 makes exactly these three consecutive form checks.
The row number and back reference are separate guards in that region. -/
theorem kept_row {c d : Circuit} {t : Tables} {i j : Nat} {old new : SlabAndRow}
    {p₁ p₂ q₁ q₂ : Word}
    (info : t.info = readInfos m base c.base.numWords)
    (index : d.base.andRows[i]? = some new) (back : t.rowBack[i]? = some (.kept j))
    (bounded : ∀ k ∈ rowWords old, k < c.base.numWords)
    (fo : old.FitsU32) (fn : new.FitsU32)
    (left : AtBytes m p (andRowBytes old)) (right : AtBytes m q (andRowBytes new))
    (bp : p + (andRowBytes old).length < 2^60) (bq : q + (andRowBytes new).length < 2^60)
    (first : FormRemap m (w64 p) (w64 q) base p₁ q₁)
    (second : FormRemap m p₁ q₁ base p₂ q₂)
    (third : FormRemap m p₂ q₂ base a b) :
    RowTag.Ok true c d t j old (.kept i) ∧
    a = w64 (p + (andRowBytes old).length) ∧ b = w64 (q + (andRowBytes new).length) := by
  obtain ⟨lab, lc⟩ := left.split
  obtain ⟨la, lb⟩ := lab.split
  obtain ⟨rab, rc⟩ := right.split
  obtain ⟨ra, rb⟩ := rab.split
  simp only [andRowBytes, List.length_append, ← Nat.add_assoc] at bp bq lc rc ⊢
  simp only [rowWords, List.forall_mem_append] at bounded
  obtain ⟨ea, pa, rfl, rfl⟩ := form_rename info bounded.1.1 fo.1 fn.1 la ra (by omega) (by omega) first
  obtain ⟨eb, pb, rfl, rfl⟩ := form_rename info bounded.1.2 fo.2.1 fn.2.1 lb rb (by omega) (by omega) second
  obtain ⟨ec, pc, e, f⟩ := form_rename info bounded.2 fo.2.2 fn.2.2 lc rc bp bq third
  have rename : new = renRow t.place old := by
    cases new
    dsimp only at ea eb ec
    rw [ea, eb, ec]; rfl
  refine ⟨⟨(List.getElem?_eq_some_iff.mp index).1, back, index.trans (congrArg some rename), ?_⟩, e, f⟩
  simp only [Plain, rowWords, List.forall_mem_append] at pa pb pc ⊢
  exact ⟨⟨pa,pb⟩,pc⟩

/-- The three calls from the kept-row branch, before the optional
fourth call for a product. -/
def threeForms (p q info : Wire) : SemM (Wire × Wire) := do
  let (p₁,q₁) ← checkRemapForm p q info
  let (p₂,q₂) ← checkRemapForm p₁ q₁ info
  checkRemapForm p₂ q₂ info

theorem kept_row_bwp {book : SemBook} {K : BookContracts book} (h₃ : K 3 = walkC)
    {c d : Circuit} {t : Tables} {i j : Nat} {old new : SlabAndRow}
    {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {on : Bool} {n : Nat} {es : ESt}
    {x y w : Wire} (bx : x.id < n) (by' : y.id < n) (bw : w.id < n)
    (initX : V x.id = w64 p) (initY : V y.id = w64 q)
    (info : t.info = readInfos m (V w.id) c.base.numWords)
    (index : d.base.andRows[i]? = some new) (back : t.rowBack[i]? = some (.kept j))
    (bounded : ∀ k ∈ rowWords old, k < c.base.numWords)
    (fo : old.FitsU32) (fn : new.FitsU32)
    (left : AtBytes m p (andRowBytes old)) (right : AtBytes m q (andRowBytes new))
    (bp : p + (andRowBytes old).length < 2^60) (bq : q + (andRowBytes new).length < 2^60) :
    SemBWP m sponge (ContractCallOk K m) V g on n es (threeForms x y w) (fun o n' _ =>
      n ≤ n' ∧ o.1.id < n' ∧ o.2.id < n' ∧
      (on = true → RowTag.Ok true c d t j old (.kept i) ∧
        V o.1.id = w64 (p + (andRowBytes old).length) ∧ V o.2.id = w64 (q + (andRowBytes new).length))) := by
  unfold threeForms
  refine (checkRemapForm_bwp h₃ bx by' bw).step ?_
  rintro ⟨x₁,y₁⟩ _ _ _ ⟨_, b1, b2, h1⟩
  dsimp only at b1 b2 h1 ⊢
  refine (checkRemapForm_bwp h₃ b1 b2 (by omega)).step ?_
  rintro ⟨x₂,y₂⟩ _ _ _ ⟨_, b3, b4, h2⟩
  dsimp only at b3 b4 h2 ⊢
  refine (checkRemapForm_bwp h₃ b3 b4 (by omega)).weaken ?_
  intro o _ _ _ ⟨_, b5, b6, h3⟩
  rw [initX, initY] at h1
  exact ⟨by omega, b5, b6, fun active =>
    kept_row info index back bounded fo fn left right bp bq (h1 active) (h2 active) (h3 active)⟩

/-- Offset recorded by the flat SLBC reader before row j, from the
start of the kernel payload. -/
def rowOffset (c : SlabCircuit) (j : Nat) :=
  32 + (c.pubIoWords.flatMap u32Bytes).length + ((c.andRows.take j).flatMap andRowBytes).length

theorem decoded_row {k : Decoded} {a b j : Nat} {r : SlabAndRow}
    (decoded : decodeCanonical (circuitPart m p a) (orderPart m p a b) = some k)
    (flat : k.code.blocks = []) (index : k.code.andRows[j]? = some r) :
    r.FitsU32 ∧ AtBytes m (8*p + 40 + rowOffset k.code j) (andRowBytes r) ∧
    rowOffset k.code j + (andRowBytes r).length ≤ a := by
  obtain ⟨fit, body, _, _⟩ := decoded_parts decoded
  have placed := AtBytes.part m p 40 a
  have size := seg_length m p 40 a
  unfold circuitPart at body
  rw [body] at placed size
  have length := List.getElem?_eq_some_iff.mp index
  have parts : k.code.andRows = k.code.andRows.take j ++ r :: k.code.andRows.drop (j+1) := by
    rw [← length.2, ← List.drop_eq_getElem_cons length.1, List.take_append_drop]
  unfold Decoded.bc specBytes at placed size
  rw [parts, List.flatMap_append, List.flatMap_cons] at placed size
  obtain ⟨s,_⟩ := placed.split
  obtain ⟨s,_⟩ := s.split
  obtain ⟨s,_⟩ := s.split
  obtain ⟨s,_⟩ := s.split
  obtain ⟨_,rows⟩ := s.split
  obtain ⟨_,here⟩ := rows.split
  obtain ⟨row,_⟩ := here.split
  have u : ∀ k, (u32Bytes k).length = 4 := fun _ => rfl
  refine ⟨fit.2.2.2.2.1 r (List.mem_of_getElem? index), ?_, ?_⟩
  · simp only [flat, List.isEmpty_nil, ↓reduceIte, List.length_append, List.length_nil,
      Nat.add_zero, rowOffset, u, ← Nat.add_assoc] at row ⊢
    exact row
  · simp only [flat, List.isEmpty_nil, ↓reduceIte, List.length_append, List.length_nil, u] at size
    unfold rowOffset
    omega

/-- Both byte slices are taken from the two accepted canonical decodes.
Here the caller still supplies the row indices, the checked backlink,
the cursor values at these indices, and the bound from the old scan.
The region 4 offset and region 5 tag loops must establish those facts. -/
theorem kept_from_frames {book : SemBook} {K : BookContracts book} (h₃ : K 3 = walkC)
    {c d : Decoded} {t : Tables} {i j : Nat} {old new : SlabAndRow}
    {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {x y w : Wire} (bx : x.id < n) (by' : y.id < n) (bw : w.id < n)
    {a₀ b₀ a₁ b₁ : Nat}
    (left : decodeCanonical (circuitPart m p a₀) (orderPart m p a₀ b₀) = some c)
    (right : decodeCanonical (circuitPart m q a₁) (orderPart m q a₁ b₁) = some d)
    (flat : c.code.blocks = []) (flat' : d.code.blocks = [])
    (size : 8*p + 40 + a₀ < 2^60) (size' : 8*q + 40 + a₁ < 2^60)
    (initX : V x.id = w64 (8*p + 40 + rowOffset c.code j))
    (initY : V y.id = w64 (8*q + 40 + rowOffset d.code i))
    (info : t.info = readInfos m (V w.id) c.code.numWords)
    (src : c.code.andRows[j]? = some old) (dst : d.code.andRows[i]? = some new)
    (back : t.rowBack[i]? = some (.kept j)) (bounded : ∀ k ∈ rowWords old, k < c.code.numWords) :
    SemBWP m sponge (ContractCallOk K m) V g true n es (threeForms x y w) (fun o n' _ =>
      n ≤ n' ∧ o.1.id < n' ∧ o.2.id < n' ∧ RowTag.Ok true c.circuit d.circuit t j old (.kept i) ∧
      V o.1.id = w64 (8*p + 40 + rowOffset c.code j + (andRowBytes old).length) ∧
      V o.2.id = w64 (8*q + 40 + rowOffset d.code i + (andRowBytes new).length)) := by
  obtain ⟨fo, lo, l⟩ := decoded_row left flat src
  obtain ⟨fn, ln, r⟩ := decoded_row right flat' dst
  refine (kept_row_bwp (c := c.circuit) (d := d.circuit) (t := t) (i := i) (j := j)
    h₃ bx by' bw initX initY info dst back bounded fo fn lo ln (by omega) (by omega)).weaken ?_
  exact fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 rfl⟩

open Dsig.Compiler.SlabSupercompileTables (control cheaper rXor controlTables noFactors)
open Dsig.Compiler.SlabSupercompile (Same)

/- The retained row of the deletion example starts six bytes into a
word in the old SLBC, and on a word boundary in the new SLBC. The
following arena contains those two slices and the five word-info records.
The two byte equalities below check the contents against the codec. -/
private def exampleMem : Heap := SemVmLinks.heapOf [
  (0,0), (0,0), (0x3000000000000,0x30000), (0x1000000000000,0),
  (0,0), (0,0), (0x300000003,0), (1,0),
  (1,0), (0,0), (1,1), (0,0), (1,2), (0,0), (1,3), (0,0), (0,0), (1,0)]

private theorem exampleBytes :
    AtBytes exampleMem 6 (andRowBytes rXor) ∧ AtBytes exampleMem 64 (andRowBytes rXor) ∧
    controlTables.info = readInfos exampleMem 16 5 := by
  unfold AtBytes
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem three_checks :
    FormRemap exampleMem 6 64 16 18 76 ∧ FormRemap exampleMem 18 76 16 30 88 ∧
    FormRemap exampleMem 30 88 16 60 118 := by
  have reads (n : Nat) (h : n < 2^60) := reads_of_heap exampleMem n h
  refine ⟨⟨_,_,_, reads 6 (by decide), reads 64 (by decide), rfl, .nil _ _⟩,
    ⟨_,_,_, reads 18 (by decide), reads 76 (by decide), rfl, .nil _ _⟩,
    ⟨_,_,_, reads 30 (by decide), reads 88 (by decide), rfl, ?_⟩⟩
  refine .cons (reads 42 (by decide)) (reads 100 (by decide)) ?_
    (.cons (reads 48 (by decide)) (reads 106 (by decide)) ?_
      (.cons (reads 54 (by decide)) (reads 112 (by decide)) ?_ (.nil _ _)))
  all_goals unfold Matches; decide +kernel

/-- Reconstruct the certificate using the three reads for the kept row.
The remaining obligations, including the deleted row and its reverse
reference, are checked by reduction on the concrete tables. -/
theorem drop_from_reads : controlTables.Ok beforeDrop.circuit afterDrop.circuit ∧
    Same beforeDrop.circuit afterDrop.circuit := by
  obtain ⟨left, right, info⟩ := exampleBytes
  obtain ⟨a, b, c⟩ := three_checks
  have keep := (kept_row (c := control) (d := cheaper) (t := controlTables)
    (i := 0) (j := 1) info rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    left right (by decide) (by decide) a b c).1
  have good : controlTables.Ok control cheaper := by
    refine ⟨⟨rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, noFactors rfl⟩
    intro j hj
    change j < 2 at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · decide +kernel
    · exact keep
  exact ⟨good, good.same⟩

#assert_std_axioms improve_walk reads_of_heap first_match remap_of_record scan_from_record kept_row
  scanOneForm_bwp kept_row_bwp decoded_row kept_from_frames drop_from_reads

end PanZk.Zkvm.KernelBountyLeg
