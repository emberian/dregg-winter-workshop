import PanZk.Authmesh.Pool5JoinSplitEvmSlabEmit

/-!
# Depth-16 EVM JoinSplit with committed permutation boundaries

The ordinary JoinSplit body still emits all non-permutation constraints, including
padding and the inter-block XOR. Logical slot addresses preserve its existing
sponge semantics. Only the boundary words and 12-round checkpoints are stored.
The SLBC and the ordered permutation ports must be verified on the same table.
-/

namespace PanZk.Authmesh.Pool5JoinSplitEvm.Ports

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open PanZk.Authmesh.PoolSpend (poolDomain)
open PanZk.Authmesh.UniformBlindVc (absorbIntoSlotW)
open PanZk.Authmesh.Pool5JoinSplitAndPoi (JsHash)
open PanZk.Authmesh.Keccak256Slab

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

def compact (c : SlabCircuit) : SlabCircuit where
  numWords := wordCount
  pubIoWords := c.pubIoWords.map physical
  andRows := c.andRows.map relocateRow

theorem relocateLin_eval (l : SlabLin) (w : Nat → BitVec 64) :
    (relocateLin l).eval w = l.eval (w ∘ physical) := by
  simp [SlabLin.eval, relocateLin, List.foldl_map]

theorem lift_rows (s : SlabSt) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (compact s.toCircuit).Sat pubIo w) :
    s.toCircuit.Sat pubIo (w ∘ physical) := by
  rcases h with ⟨hlen, hpub, hrows, _, _⟩
  refine ⟨by simpa [compact] using hlen, ?_, ?_, by simp [SlabSt.toCircuit],
    by simp [SlabCircuit.allShoutReads, SlabSt.toCircuit]⟩
  · intro k hk hkw
    simpa [compact] using hpub k hk (by simpa [compact] using hkw)
  · intro r hr
    have hh := hrows (relocateRow r) (by
      simp only [SlabCircuit.allAndRows, compact, SlabSt.toCircuit, List.flatMap_nil,
        List.nil_append] at hr ⊢
      exact List.mem_map.mpr ⟨r, hr, rfl⟩)
    simpa only [SlabAndRow.Sat, relocateRow, relocateLin_eval] using hh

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
      (hsat _ (List.mem_append_left _ (List.mem_reverse.mpr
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

/-- Soundness of the JSP1 glue rows for every statement and table, given
`Checkpoints` on the port words. That hypothesis is the Keccak relation the
Rust in-place coprocessor proves on the same table; no Lean theorem
discharges it. -/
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
    Nonempty (ValidPool5JoinSplitEvm depth poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset
      pubOut recipient memoHash) := by
  have ports := checkpoints.boundaries
  let w := table ∘ physical
  have hl : logical.Sat (mkEvmJsPubIo poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset
      pubOut recipient memoHash) w := lift_rows _ _ _ hsat
  have hSpec : SlabSoundPub w (pool5JoinSplitEvmM kPorts tPorts depth)
      (fun out => out.toPubIo w)
      (fun out => Nonempty (ValidPool5JoinSplitEvm depth (out.poolScope.vals w) (out.poolRoot.vals w)
        (out.nf0.vals w) (out.nf1.vals w) (out.cmOut0.vals w) (out.cmOut1.vals w)
        (out.cmOut2.vals w) (out.pubAsset.vals w) (out.pubOut.vals w) (out.recipient.vals w)
        (out.memoHash.vals w))) := by
    unfold pool5JoinSplitEvmM
    refine (allocEvmJsPub_pubSound w).then_priv
      (fun pub s => pool5JoinSplitEvmBody_pubIoRev kPorts tPorts depth pub s)
      (fun pub s => by rw [pool5JoinSplitEvmBody_fst])
      (fun pub _ => ?_)
    refine (pool5JoinSplitEvmBody_sound w kPorts tPorts depth (by decide)
      (kPorts_sound w ports) (tPorts_sound w ports) pub).weaken fun out ⟨hEq, hValid⟩ => ?_
    rwa [hEq]
  obtain ⟨hio, hValid⟩ := SlabM.run_sound hSpec hl
  exact evmJsValid_of_pubIo depth w poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut
    recipient memoHash h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ hio hValid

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

end PanZk.Authmesh.Pool5JoinSplitEvm.Ports

#assert_std_axioms
  PanZk.Authmesh.Pool5JoinSplitEvm.Ports.compact_sat_implies_valid
