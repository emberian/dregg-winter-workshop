import PanZk.Pool.Pool5JoinSplitEvmSlabEmit

/-!
# Depth-16 EVM JoinSplit with committed permutation boundaries

The ordinary JoinSplit body still emits all non-permutation constraints, including
padding and the inter-block XOR. Logical slot addresses preserve its existing
sponge semantics. Only the boundary words and 12-round checkpoints are stored.
The SLBC and the ordered permutation ports must be verified on the same table.
-/

namespace PanZk.Pool.Pool5JoinSplitEvm.Ports

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend (poolDomain)
open PanZk.Authmesh.UniformBlindVc (absorbIntoSlotW)
open PanZk.Pool.Pool5JoinSplitAndPoi (JsHash)
open PanZk.Keccak.Keccak256Slab
open PanZk.Pool.Pool5Spend.SlabAt

set_option autoImplicit false

def depth := 16
def kCount := evmJsK256Slots depth
def kBase (slot : Nat) := 1024 + 625 * slot
def tBase (slot : Nat) := kBase kCount + 325 * slot

def kPorts : K256Hash where
  hash := fun slot {n} pfx msg =>
    keccak256SlotsW ((List.range (k256Blocks (pfx.length + 8 * n))).map
      (fun i => kBase (slot + i))) pfx msg
  hash_pubIoRev := fun _ {_} _ _ _ => rfl

def tPorts : JsHash where
  hash := fun slot {_} pfx msg => absorbIntoSlotW (tBase slot) pfx msg poolDomain
  hash_pubIoRev := fun _ {_} _ _ _ => rfl

def logical : SlabCircuit := SlabM.build (pool5JoinSplitEvmM kPorts tPorts depth)

/-- 859 ordinary words, one common zero, then 17 rate words, a checkpoint
for each full permutation and 25 output words per port. The second block
of a note inherits the first block's capacity. -/
def zeroWord := 859
def kStart (slot : Nat) := zeroWord + 1 + 67 * slot
def tStart (slot : Nat) := kStart kCount + 42 * slot
def wordCount := tStart evmJsTsSlots

def kSecond (s : Nat) : Bool :=
  s == 1 || s == depth + 3 || (s ≥ 2 * (depth + 2) && s % 2 == 1)

def physical (i : Nat) : Nat :=
  if i < kBase 0 then i
  else if i < tBase 0 then
    let s := (i - kBase 0) / 625
    let j := (i - kBase 0) % 625
    if j < 17 then kStart s + j
    else if j < 25 then
      if kSecond s then kStart (s - 1) + 42 + j else zeroWord
    else if 300 ≤ j && j < 325 then kStart s + 17 + (j - 300)
    else if 600 ≤ j then kStart s + 42 + (j - 600)
    else wordCount -- unreachable interior, fails the emitter bounds check
  else
    let s := (i - tBase 0) / 325
    let j := (i - tBase 0) % 325
    if j < 17 then tStart s + j
    else if j < 25 then zeroWord
    else if 300 ≤ j then tStart s + 17 + (j - 300)
    else wordCount

def relocateLin (l : SlabLin) : SlabLin :=
  { l with terms := l.terms.map fun t => (physical t.1, t.2) }

def relocateRow (r : SlabAndRow) : SlabAndRow :=
  ⟨relocateLin r.a, relocateLin r.b, relocateLin r.c⟩

def relocateMul (r : SlabMul64Row) : SlabMul64Row :=
  ⟨relocateLin r.lhs, relocateLin r.rhs, relocateLin r.lo, relocateLin r.hi⟩

def compact (c : SlabCircuit) : SlabCircuit where
  numWords := wordCount
  pubIoWords := c.pubIoWords.map physical
  andRows := c.andRows.map relocateRow
  mulRows := c.mulRows.map relocateMul

theorem relocateLin_eval (l : SlabLin) (w : Nat → BitVec 64) :
    (relocateLin l).eval w = l.eval (w ∘ physical) := by
  simp [SlabLin.eval, relocateLin, List.foldl_map]

theorem lift_rows (s : SlabSt) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (compact s.toCircuit).Sat pubIo w) :
    s.toCircuit.Sat pubIo (w ∘ physical) := by
  rcases h with ⟨hlen, hpub, hrows, hmuls, _⟩
  refine ⟨by simpa [compact] using hlen, ?_, ?_, ?_,
    by simp [SlabCircuit.allShoutReads, SlabSt.toCircuit]⟩
  · intro k hk hkw
    simpa [compact] using hpub k hk (by simpa [compact] using hkw)
  · intro r hr
    have hh := hrows (relocateRow r) (by
      simp only [SlabCircuit.allAndRows, compact, SlabSt.toCircuit, List.flatMap_nil,
        List.nil_append] at hr ⊢
      exact List.mem_map.mpr ⟨r, hr, rfl⟩)
    simpa only [SlabAndRow.Sat, relocateRow, relocateLin_eval] using hh
  · intro r hr
    have hh := hmuls (relocateMul r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    simpa only [SlabMul64Row.Sat, relocateMul, relocateLin_eval] using hh

/-- Mathematical relation discharged by the checkpointed coprocessor. -/
def Boundaries (v : Nat → BitVec 64) : Prop :=
  (∀ s, s < kCount → PortOk v (kBase s)) ∧
  (∀ s, s < evmJsTsSlots → ∀ j, j < 25 →
    v (tBase s + 300 + j) = keccakP12 (fun i => v (tBase s + i)) j)

/-- The two halves use different round constants. -/
theorem splitF (s : Nat → BitVec 64) : keccakF s = keccakP12 (keccakFRounds 12 s) := by
  unfold keccakF keccakFRounds keccakP12 keccakRounds
  rw [show List.range 24 = List.range 12 ++ (List.range 12).map (12 + ·) by decide,
    List.foldl_append, List.foldl_map]
  rfl

def Checkpoints (v : Nat → BitVec 64) : Prop :=
  (∀ s, s < kCount →
    (∀ j, j < 25 → v (kBase s + 300 + j) = keccakFRounds 12 (fun i => v (kBase s + i)) j) ∧
    (∀ j, j < 25 → v (kBase s + 600 + j) = keccakP12 (fun i => v (kBase s + 300 + i)) j)) ∧
  (∀ s, s < evmJsTsSlots → ∀ j, j < 25 →
    v (tBase s + 300 + j) = keccakP12 (fun i => v (tBase s + i)) j)

theorem Checkpoints.boundaries {v : Nat → BitVec 64} (h : Checkpoints v) : Boundaries v := by
  refine ⟨fun s hs j hj => ?_, h.2⟩
  rw [splitF]
  exact ((h.1 s hs).2 j hj).trans (keccakRounds_congr (h.1 s hs).1 12 j hj)

theorem kPorts_sound (w : Nat → BitVec 64) (h : Boundaries w) :
    kPorts.Sound w kCount := by
  intro slot n pfx msg hs
  apply keccak256PortsW_sound
  · simp
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have := List.mem_range.mp hi
    exact h.1 _ (by omega)

theorem tPorts_sound (w : Nat → BitVec 64) (h : Boundaries w) :
    tPorts.Sound w evmJsTsSlots := by
  intro slot hs n pfx msg _
  let base := tBase slot
  change SlabSound w (absorbIntoSlotW base pfx msg poolDomain) _
  constructor
  intro s hsat
  have hin : ∀ j, j < 25 → w (base + j) = limbOfBytes
      (padBlockByte (pfx ++ (msg.vals w).flatMap le8) poolDomain) j := by
    intro j hj
    have ha := (absorbRow_sat_iff w base pfx msg.indices poolDomain j).1
      (hsat.1 _ (List.mem_append_left _ (List.mem_reverse.mpr
        (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))
    rwa [WVec.map_indices] at ha
  have hout : ∀ j, j < 4 → w (base + 300 + j) =
      turboShakeOut (pfx ++ (msg.vals w).flatMap le8) poolDomain j :=
    fun j hj => (h.2 slot hs j (by omega)).trans (keccakRounds_congr hin 12 j (by omega))
  simp only [absorbIntoSlotW, WVec.vals, allocRangeWords, List.map_cons, List.map_nil,
    WWord.val, turboShake1Block32]
  have e0 := hout 0 (by decide)
  simp only [Nat.add_zero] at e0
  rw [e0, hout 1 (by decide), hout 2 (by decide), hout 3 (by decide)]
  rfl

/-- Input `1`'s gadget starts at word `400` of the logical circuit. -/
theorem in1Base_eq : evmJsIn1Base kPorts tPorts depth evmJsPub evmJsBodyEntry = 400 := by
  set_option maxRecDepth 100000 in rfl

/-- Below `kBase 0 = 1024` the relocation is the identity. -/
theorem physical_of_lt {i : Nat} (h : i < 1024) : physical i = i := by
  unfold physical kBase
  rw [ite_eq_left (by omega)]

/-- An input opening at a logical base below the port region sits at the same table words. -/
theorem evmJsInputAt_physical (table : Nat → BitVec 64) {b : Nat} (hb : b + 24 ≤ 1024) {d : Nat}
    {poolRoot poolScope txAsset nf : List (BitVec 64)} {inVal : Nat}
    {v : ValidEvmJsInput d poolRoot poolScope txAsset nf inVal}
    (h : EvmJsInputAt (table ∘ physical) b v) : EvmJsInputAt table b v := by
  have e : ∀ i, b ≤ i → i < b + 24 → (table ∘ physical) i = table i := fun i _ hi => by
    simp only [Function.comp_apply, physical_of_lt (show i < 1024 by omega)]
  have ew : ∀ k n, k + n ≤ 24 → wordsAt (table ∘ physical) (b + k) n = wordsAt table (b + k) n :=
    fun k n hkn => wordsAt_congr fun i h1 h2 => e i (by omega) (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨fun hd => ?_, fun hd => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e b (Nat.le_refl _) (by omega)]; exact a1 hd
  · rw [← e b (Nat.le_refl _) (by omega)]; exact a2 hd
  · rw [← ew 2 4 (by omega)]; exact a3
  · rw [← ew 6 4 (by omega)]; exact a4
  · rw [← ew 10 4 (by omega)]; exact a5
  · rw [← e (b + 14) (by omega) (by omega), ← e (b + 15) (by omega) (by omega)]; exact a6
  · rw [← ew 16 4 (by omega)]; exact a7
  · rw [← ew 20 3 (by omega)]; exact a8
  · rw [← e (b + 23) (by omega) (by omega)]; exact a9

/-- Soundness of the JSP1 glue rows for every statement and table, given
`Checkpoints` on the port words. That hypothesis is the Keccak relation the
Rust in-place coprocessor proves on the same table; no Lean theorem
discharges it. The spend's two input openings (dummy flag, `skSpend`,
`guardRoot`, `asset`, amount, `appTag`, `salt`, `leafIdx`) are the table's own
words from `48` and from `400` (`EvmJsInputAt`). -/
theorem compact_sat_implies_valid
    (poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient memoHash :
      List (BitVec 64))
    (h1 : poolScope.length = 4) (h2 : poolRoot.length = 4) (h3 : nf0.length = 4)
    (h4 : nf1.length = 4) (h5 : cmOut0.length = 4) (h6 : cmOut1.length = 4)
    (h7 : cmOut2.length = 4) (h8 : pubAsset.length = 4) (h9 : pubOut.length = 4)
    (h10 : recipient.length = 4)
    (table : Nat → BitVec 64) (checkpoints : Checkpoints (table ∘ physical))
    (hsat : (compact logical).Sat
      (mkEvmJsPubIo poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient
        memoHash) table) :
    ∃ V : ValidPool5JoinSplitEvm depth poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset
      pubOut recipient memoHash,
      EvmJsInputAt table 48 V.in0 ∧ EvmJsInputAt table 400 V.in1 := by
  have ports := checkpoints.boundaries
  let w := table ∘ physical
  have hl : logical.Sat (mkEvmJsPubIo poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset
      pubOut recipient memoHash) w := lift_rows _ _ _ hsat
  obtain ⟨hio, -⟩ := SlabM.run_sound (pool5JoinSplitEvmM_pubSound w kPorts tPorts depth) hl
  have hpos := SlabM.run_soundAt (pool5JoinSplitEvmM_soundAt w kPorts tPorts depth (by decide)
    (kPorts_sound w ports) (tPorts_sound w ports)) hl
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ :=
    evmJsPubIo_eq w poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient
      memoHash h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ hio
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  obtain ⟨V, hv0, hv1⟩ := hpos
  rw [in1Base_eq] at hv1
  exact ⟨V, evmJsInputAt_physical table (by decide) hv0,
    evmJsInputAt_physical table (by decide) hv1⟩

def portIndex (s off j : Nat) : Nat :=
  physical ((if s < kCount then kBase s else tBase (s - kCount)) + off + j)

def portOffsets (s : Nat) : List Nat := if s < kCount then [0, 300, 600] else [0, 300]

/-- JSP2 leaves the JSP1 addresses and glue rows intact. The extra states
are stored after them, in port order. Offsets are in logical words as for
`portIndex`, so offsets 150 and 450 denote rounds 6 and 18. -/
def quarterWordCount := wordCount + 50 * kCount + 25 * evmJsTsSlots

def quarterCompact (c : SlabCircuit) : SlabCircuit :=
  { compact c with numWords := quarterWordCount }

def quarterOffsets (s : Nat) : List Nat :=
  if s < kCount then [0, 150, 300, 450, 600] else [0, 150, 300]

def quarterIndex (s off j : Nat) : Nat :=
  if off = 150 then
    if s < kCount then wordCount + 50 * s + j
    else wordCount + 50 * kCount + 25 * (s - kCount) + j
  else if off = 450 then wordCount + 50 * s + 25 + j
  else portIndex s off j

/-- Four-byte tag, ordered ports (LE32 word indices), then the glue SLBC.
The type and number of ports are fixed by the version. The glue must still
fit in the original prefix, even with extra checkpoints. -/
private def encodeWith (tag : String) (c : SlabCircuit) (offsets : Nat → List Nat)
    (index : Nat → Nat → Nat → Nat) : IO ByteArray := do
  unless logical.numWords == zeroWord && logical.pubIoWords == List.range 44 &&
      kCount == 42 && evmJsTsSlots == 6 && wordCount == 3926 &&
      c.andRows.all (fun r => [r.a, r.b, r.c].all fun l =>
        l.terms.all fun t => t.1 < wordCount) do
    throw (IO.userError s!"unexpected JoinSplit layout ({logical.numWords}, {wordCount})")
  let mut buf := tag.toUTF8
  for s in [:kCount + evmJsTsSlots] do
    for off in offsets s do
      for j in [:25] do
        let i := index s off j
        unless i < c.numWords do throw (IO.userError "out-of-bounds port")
        buf := pushU32LE buf i
  IO.println s!"JoinSplit d16: words={c.numWords} pubIo={c.pubIoWords.length} rows={c.andRows.length}"
  return buf ++ encodeSlabCircuitSlbc c

def encode : IO ByteArray := encodeWith "JSP1" (compact logical) portOffsets portIndex

def encodeQuarter : IO ByteArray :=
  encodeWith "JSP2" (quarterCompact logical) quarterOffsets quarterIndex

end PanZk.Pool.Pool5JoinSplitEvm.Ports

#assert_std_axioms
  PanZk.Pool.Pool5JoinSplitEvm.Ports.compact_sat_implies_valid
