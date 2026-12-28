-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.UniformZkByteCodec
import Dsig.Spine.OpeningMerkleBind
import Dsig.Tactics.StdAxioms

/-!
# Flow order admission at the SLP1 wire boundary

The input starts after the chain digest and the fee commitment. The SLBC4
circuit has word rows, integer multipliers, and wiring. It uses the full
Everyday80 opening. This module describes that one wire shape, independently
of the word-only decoder. The public receiver still has to bind the circuit,
public words and context and check the entire proof on Chain.
-/

namespace Dsig.Spine.FlowAdmissionCodec

open Dsig.Spine.BinPcsVerify hiding Proof
open Dsig.Spine.UniformZkByteCodec

set_option autoImplicit false

abbrev Triple := E × E × E

structure Layer where
  rounds : List Triple
  children : List (E × E)

/-- The fields of dsig-slab's IntMulProof, in wire order. -/
structure IntMul where
  roots : List E
  trees : List Layer
  columns : List E
  twistMask : E
  twist : List Triple
  baseEvals : List E
  bSums : List E
  baseTrees : List Layer
  bitRounds : List (E × E)
  maskPart : E
  gather : List (E × E)
  segVal : E
  maskGather : List (E × E)
  maskVal : E

structure Proof where
  andProof : HiddenProofWire WordAndProofWire
  mulProofs : List (HiddenProofWire IntMul)
  wiringProof : HiddenProofWire WiringProofWire
  opening : Zku1OpeningWire

private def two (v : E × E) := [v.1, v.2]
private def three (v : Triple) := [v.1, v.2.1, v.2.2]

/-! ## Input values for the hiding runs of FlatC -/

structure Run where
  kind : Nat
  sent : List E
  products : List E
  cross : List E
  opened : List E

private def run {α : Type} (kind : Nat) (values : α → List E) (p : HiddenProofWire α) : Run :=
  ⟨kind, values p.inner, p.products, p.cross, p.opened⟩

private def wordValues (p : WordAndProofWire) :=
  p.outer.flatten ++ three p.finals ++ p.inner.flatMap two ++ [p.segVal]

private def layerValues (l : Layer) := l.rounds.flatMap three ++ l.children.flatMap two

/-- IntMulProof::received_values includes the public columns immediately
after the first tree batch. They are absent from padded_values. -/
def IntMul.received (p : IntMul) : List E :=
  p.roots ++ p.trees.flatMap layerValues ++ p.columns ++ [p.twistMask] ++
    p.twist.flatMap three ++ p.baseEvals ++ p.bSums ++ p.baseTrees.flatMap layerValues ++
    p.bitRounds.flatMap two ++ [p.maskPart] ++ p.gather.flatMap two ++ [p.segVal] ++
    p.maskGather.flatMap two ++ [p.maskVal]

/-- Wiring takes all block sums before the rounds of the first block. -/
private def wiringValues (p : WiringProofWire) :=
  p.parts.map (·.sum) ++ p.parts.flatMap (fun b => b.rounds.flatMap two ++ [b.value])

def Proof.runs (p : Proof) : List Run :=
  [run 0 wordValues p.andProof] ++ p.mulProofs.map (run 1 IntMul.received) ++
    [run 3 wiringValues p.wiringProof]

def Proof.batchSent (p : Proof) : List E :=
  p.opening.batch.rounds.flatMap two ++ [p.opening.batch.value]

/-! ## SlabCircuitProof::to_bytes, including the nested BinPcsProof -/

private def counted {α : Type} (write : α → Bytes) (xs : List α) : Bytes :=
  le64 xs.length ++ xs.flatMap write

private def pairBytes (p : E × E) := extsBytes (two p)
private def tripleBytes (p : Triple) := extsBytes (three p)

private def writeWord (p : WordAndProofWire) : Bytes :=
  le64 p.outer.length ++ le64 (p.outer.headD []).length ++ p.outer.flatMap extsBytes ++
    tripleBytes p.finals ++ counted pairBytes p.inner ++ extBytes p.segVal

private def writeLayer (l : Layer) : Bytes :=
  counted tripleBytes l.rounds ++ counted pairBytes l.children

def IntMul.encode (p : IntMul) : Bytes :=
  counted extBytes p.roots ++ counted writeLayer p.trees ++ counted extBytes p.columns ++
    extBytes p.twistMask ++ counted tripleBytes p.twist ++ counted extBytes p.baseEvals ++
    counted extBytes p.bSums ++ counted writeLayer p.baseTrees ++ counted pairBytes p.bitRounds ++
    extBytes p.maskPart ++ counted pairBytes p.gather ++ extBytes p.segVal ++
    counted pairBytes p.maskGather ++ extBytes p.maskVal

private def writeWiring (p : WiringProofWire) : Bytes :=
  counted (fun b => le64 b.rounds.length ++ extBytes b.sum ++
    b.rounds.flatMap pairBytes ++ extBytes b.value) p.parts

private def writeHidden {α : Type} (write : α → Bytes) (p : HiddenProofWire α) : Bytes :=
  let inner := write p.inner
  le64 inner.length ++ inner ++ List.replicate ((8 - inner.length % 8) % 8) 0 ++
    le64 p.products.length ++ extsBytes p.products ++ extsBytes p.cross ++ extsBytes p.opened

private def writeStage (o : Opening) :=
  counted gfBytes o.base ++ counted extBytes o.ext ++ counted id o.sibs

/-- Serialize the typed fields, without copying the cached PCS bytes. -/
def pcsBytes (p : BinPcsVerify.Proof) : Bytes :=
  counted extsBytes p.lanes ++ counted pairBytes p.sumcheck ++ counted pairBytes p.terms ++
    counted id p.roots ++ counted extBytes p.final ++ counted writeStage p.openings ++
    le64 p.nonce ++ counted (counted id) p.canopies

private def writeOpening (o : Zku1OpeningWire) : Bytes :=
  tagWord "ZKU1" ++ le64 o.profileId ++ o.root ++ counted pairBytes o.batch.rounds ++
    extBytes o.batch.value ++ pcsBytes o.pcs

def encode (p : Proof) : Bytes :=
  let op := writeOpening p.opening
  tagWord "SLP1" ++ writeHidden writeWord p.andProof ++ counted (writeHidden IntMul.encode) p.mulProofs ++
    le64 0 ++ le64 0 ++ writeHidden writeWiring p.wiringProof ++ le64 op.length ++ op

/-! ## Fixed-size multiplier payloads -/

/-- Each entry in a tree list counts pairs of children at that layer.
The number of triples starts at logRows and increases by one per layer. -/
structure MulShape where
  logRows : Nat
  groups : Nat
  trees : List Nat
  columns : Nat
  terms : Nat
  baseTrees : List Nat
  wordVars : Nat
  maskVars : Nat

def MulShape.products (s : MulShape) := s.trees.sum + s.terms + s.baseTrees.sum

private def expect {α : Type} (n : Nat) (next : Dec α) : Dec α :=
  Dec.bnd Dec.word fun actual => if actual = n then next else fun _ => none

private def vector {α : Type} (n : Nat) (read : Dec α) : Dec (List α) :=
  expect n (Dec.many read n)

private def triple : Dec Triple :=
  Dec.bnd Dec.ext fun x => Dec.fmap (x, ·) Dec.pair

private def layers (n : Nat) : List Nat → Dec (List Layer)
  | [] => Dec.ret []
  | k :: ks =>
    Dec.bnd (vector n triple) fun rs =>
    Dec.bnd (vector k Dec.pair) fun cs =>
    Dec.fmap (⟨rs, cs⟩ :: ·) (layers (n+1) ks)

private def treeBatch (n : Nat) (children : List Nat) :=
  expect children.length (layers n children)

/-- All loop bounds come from the fixed circuit. The wire supplies only
counts to compare to them. Both tree batches restart at logRows. -/
private def mulBody (s : MulShape) : Dec IntMul :=
  Dec.bnd (vector s.groups Dec.ext) fun roots =>
  Dec.bnd (treeBatch s.logRows s.trees) fun trees =>
  Dec.bnd (vector s.columns Dec.ext) fun columns =>
  Dec.bnd Dec.ext fun twistMask =>
  Dec.bnd (vector s.logRows triple) fun twist =>
  Dec.bnd (vector s.terms Dec.ext) fun baseEvals =>
  Dec.bnd (vector s.terms Dec.ext) fun bSums =>
  Dec.bnd (treeBatch s.logRows s.baseTrees) fun baseTrees =>
  Dec.bnd (vector 6 Dec.pair) fun bitRounds =>
  Dec.bnd Dec.ext fun maskPart =>
  Dec.bnd (vector s.wordVars Dec.pair) fun gather =>
  Dec.bnd Dec.ext fun segVal =>
  Dec.bnd (vector s.maskVars Dec.pair) fun maskGather =>
  Dec.fmap (⟨roots, trees, columns, twistMask, twist, baseEvals, bSums, baseTrees,
    bitRounds, maskPart, gather, segVal, maskGather, ·⟩) Dec.ext

private def readMul (s : MulShape) (bs : Bytes) : Option IntMul :=
  match mulBody s bs with
  | some (p, []) => some p
  | _ => none

/-- Preflight both framing words before the shared hidden decoder starts
reading vectors. Every inner payload here is a whole number of words. -/
private def frame (size products : Nat) (bs : Bytes) : Bool :=
  match Dec.word bs with
  | some (n, rest) =>
    n == size && match Dec.word (rest.drop size) with
      | some (m, _) => m == products
      | none => false
  | none => false

private def readHidden {α : Type} (size products : Nat) (read : Bytes → Option α) :
    Dec (HiddenProofWire α) := fun bs =>
  if frame size products bs then decodeHidden read bs else none

/-- The ten counted lists (including both batches), two additional
count words per layer, and the field payload. -/
def MulShape.byteLen (s : MulShape) : Nat :=
  let batch := fun (cs : List Nat) =>
    (cs.zipIdx.map fun (k, i) => 3 * (s.logRows + i) + 2 * k).sum
  let fields := s.groups + batch s.trees + s.columns + 3 * s.logRows + 2 * s.terms +
    batch s.baseTrees + 12 + 2 * s.wordVars + 2 * s.maskVars + 4
  8 * (10 + 2 * (s.trees.length + s.baseTrees.length)) + 40 * fields

/-! ## Opening counts

Repeated query indices coalesce. The number of fibers and siblings in a
single capture is not a wire constant. Check the full-wire lengths against
the row, leaving the actual query indices and paths to the verifier.
-/

private def stages : List Nat → List Opening → Nat → Nat → Nat → Bool
  | [], [], _, _, _ => true
  | k :: ks, o :: os, height, limit, prev =>
    let size := 2 ^ k
    let fields := if prev == 0 then o.base.length else o.ext.length + prev
    let n := fields / size
    let h := height - k
    (if prev == 0 then o.ext.isEmpty else o.base.isEmpty) &&
      fields % size == 0 && 0 < n && n ≤ limit && n ≤ 2 ^ h &&
      o.sibs.length ≤ n * h && stages ks os h n n
  | _, _, _, _, _ => false

private def pcsShape (r : Dsig.ConcreteSecurity.BinPcsPlan.Row) (p : BinPcsVerify.Proof) : Bool :=
  p.lanes.length == 1 && p.sumcheck.length == wordVars r &&
    p.terms.length == totalFolds r && p.roots.length == r.folds.length - 1 &&
    p.final.length == 2 ^ r.finalVars + 1 && p.canopies.isEmpty &&
    stages r.folds p.openings (d0 r) r.queries 0

/-! ## D12 compact circuit

The panzk-notes flow_admission_proof_verifies_and_rejects_tampering
fixture emits hidden bodies of 4784, 14888, 80744 and 1936 bytes in
this order. Its opening uses the existing 24-bit Chain row with folds 6, 3.
The four word products share one shape. Each of the two systems of sums
has thirteen accumulation rows and a last row with four products.
-/

private def wordMul : MulShape :=
  ⟨2, 1, [2,2,2,2,2,2,1], 64, 1, [1,1,1,1,1,1], 17, 9⟩

private def sumMul : MulShape :=
  ⟨0, 28, [56,30,28,28,28,28,28,28,28,28,28,28,26,16,14],
     34, 34, [34,32,32,32,32,32,26,26,26], 17, 8⟩

def mulShapes := [wordMul, sumMul]

def mulCount := mulShapes.length

private def outerRounds := 23
private def innerRounds := 23
private def wordSize := 24 + 40 * (3 * outerRounds + 4 + 2 * innerRounds)
private def wiringSize := 16 + 80 * (innerRounds + 1)
private def openingShape (o : Zku1OpeningWire) : Bool :=
  o.root.length == 32 && o.batch.rounds.length == 24 &&
    Dsig.ConcreteSecurity.BinPcsPlan.everydayHidingChainRows.any (fun r =>
      r.bitVars == 24 && r.folds == [6,3] && pcsShape r o.pcs)

/-- The hidden product counts are also checked at the frame boundary.
All three arrays of each run are read at the same count. -/
def Proof.shaped (p : Proof) : Bool :=
  (p.mulProofs.length == mulCount && p.opening.profileId == 0) &&
  (p.andProof.inner.outer.length == outerRounds &&
   p.andProof.inner.outer.all (fun xs => xs.length == 3) &&
   p.andProof.inner.inner.length == innerRounds &&
   p.wiringProof.inner.parts.map (·.rounds.length) == [innerRounds] &&
   openingShape p.opening)

/-! ## The new payload parser is a left inverse on the circuit's two shapes

These are tests on list lengths alone. No premise mentions serialized bytes,
a parse result, receiver acceptance or the contents of a field element.
-/

private def hasCount {α : Type} (xs : List α) (n : Nat) : Bool :=
  xs.length == n && n < 2^64

private def fitsLayers (n : Nat) : List Layer → List Nat → Bool
  | [], [] => true
  | l :: ls, k :: ks =>
    hasCount l.rounds n && (hasCount l.children k && fitsLayers (n+1) ls ks)
  | _, _ => false

private def fitsBatch (n : Nat) (ls : List Layer) (ks : List Nat) : Bool :=
  hasCount ls ks.length && fitsLayers n ls ks

/-- The two counted lists of base evaluations and sums have one entry
per product term. Both sets of tree layers start at the row dimension. -/
def IntMul.fits (p : IntMul) (s : MulShape) : Bool :=
  hasCount p.roots s.groups && fitsBatch s.logRows p.trees s.trees &&
  hasCount p.columns s.columns && hasCount p.twist s.logRows &&
  hasCount p.baseEvals s.terms && hasCount p.bSums s.terms &&
  fitsBatch s.logRows p.baseTrees s.baseTrees && hasCount p.bitRounds 6 &&
  hasCount p.gather s.wordVars && hasCount p.maskGather s.maskVars

open Dsig.Spine.OpeningExtractHonest (length_le64 leNat_le64)
open Dsig.Spine.OpeningFs.Query.Unrecovered (length_extBytes extOf_extBytes)

private theorem take_written {n : Nat} (b r : Bytes) (h : b.length = n) :
    Dec.take n (b ++ r) = some (b, r) := by
  simp only [Dec.take, List.take_left' h, List.drop_left' h, h, ↓reduceIte]

private theorem read_ext (x : E) (r : Bytes) :
    Dec.ext (extBytes x ++ r) = some (x, r) := by
  simp only [Dec.ext, Dec.fmap, Dec.bnd, Dec.ret, take_written _ r (length_extBytes x), extOf_extBytes]

private theorem read_pair (x : E × E) (r : Bytes) :
    Dec.pair (pairBytes x ++ r) = some (x, r) := by
  simp only [Dec.pair, Dec.bnd, Dec.fmap, Dec.ret, pairBytes, two, extsBytes,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, read_ext]

private theorem read_triple (x : Triple) (r : Bytes) :
    triple (tripleBytes x ++ r) = some (x, r) := by
  have eq : tripleBytes x = extBytes x.1 ++ pairBytes x.2 := rfl
  simp only [eq, List.append_assoc, triple, Dec.bnd, Dec.fmap, Dec.ret, read_ext, read_pair]

private theorem expect_written {α β : Type} {xs : List α} {n : Nat}
    (h : hasCount xs n = true) (d : Dec β) (r : Bytes) :
    expect n d (le64 xs.length ++ r) = d r := by
  obtain ⟨hn, lt⟩ := Bool.and_eq_true_iff.mp h
  have word : Dec.word (le64 n ++ r) = some (n, r) := by
    simp only [Dec.word, Dec.fmap, Dec.bnd, Dec.ret, take_written _ r (length_le64 n),
      leNat_le64, Nat.mod_eq_of_lt (of_decide_eq_true lt)]
  simp only [beq_iff_eq.mp hn, expect, Dec.bnd, word, ↓reduceIte]

private theorem vector_written {α : Type} {write : α → Bytes} {d : Dec α}
    (law : ∀ a r, d (write a ++ r) = some (a, r)) {xs : List α} {n : Nat}
    (h : hasCount xs n = true) (r : Bytes) :
    vector n d (counted write xs ++ r) = some (xs, r) := by
  rw [vector, counted, List.append_assoc, expect_written h,
    ← beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1]
  clear h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, Dec.many,
      Dec.bnd, Dec.fmap, Dec.ret, law, ih]

private theorem layers_written {n : Nat} {ls : List Layer} {ks : List Nat}
    (h : fitsLayers n ls ks = true) (r : Bytes) :
    layers n ks (ls.flatMap writeLayer ++ r) = some (ls, r) := by
  induction ls generalizing n ks with
  | nil => cases ks with
    | nil => rfl
    | cons => contradiction
  | cons l ls ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      obtain ⟨hr, hc, ht⟩ := (show hasCount l.rounds n = true ∧
          hasCount l.children k = true ∧ fitsLayers (n+1) ls ks = true by
        simpa only [fitsLayers, Bool.and_eq_true] using h)
      simp only [List.flatMap_cons, writeLayer, List.append_assoc, layers, Dec.bnd,
        Dec.fmap, Dec.ret, vector_written read_triple hr, vector_written read_pair hc, ih ht]

private theorem batch_written {n : Nat} {ls : List Layer} {ks : List Nat}
    (h : fitsBatch n ls ks = true) (r : Bytes) :
    treeBatch n ks (counted writeLayer ls ++ r) = some (ls, r) := by
  obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp h
  rw [treeBatch, counted, List.append_assoc, expect_written hc, layers_written hs]

private theorem mul_written (p : IntMul) (s : MulShape) (h : p.fits s = true) (r : Bytes) :
    mulBody s (p.encode ++ r) = some (p, r) := by
  simp only [IntMul.fits, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hr, ht, hc, hw, he, hs, hb, hi, hg, hm⟩ := h
  simp only [IntMul.encode, List.append_assoc, mulBody, Dec.bnd, Dec.fmap, Dec.ret, read_ext,
    vector_written read_ext hr, batch_written ht, vector_written read_ext hc,
    vector_written read_triple hw, vector_written read_ext he, vector_written read_ext hs,
    batch_written hb, vector_written read_pair hi, vector_written read_pair hg,
    vector_written read_pair hm]

/-- Decode one of the two inner multiplier payloads, without its seal. -/
def decodeMultiplier (i : Fin mulCount) := readMul (mulShapes.get i)

theorem decodeMultiplier_encode (i : Fin mulCount) (p : IntMul)
    (h : p.fits (mulShapes.get i) = true) : decodeMultiplier i p.encode = some p := by
  have law := mul_written p (mulShapes.get i) h []
  rw [List.append_nil] at law
  unfold decodeMultiplier readMul
  rw [law]

#assert_std_axioms decodeMultiplier_encode

private def readRest (a : HiddenProofWire WordAndProofWire) (bs : Bytes) : Option Proof := do
  let (m₀, bs) ← readHidden wordMul.byteLen wordMul.products (readMul wordMul) bs
  let (m₁, bs) ← readHidden sumMul.byteLen sumMul.products (readMul sumMul) bs
  let (0, bs) ← Dec.word bs | none
  let (0, bs) ← Dec.word bs | none
  let (w, bs) ← readHidden wiringSize 0 decodeWiringProof bs
  let (len, op) ← Dec.word bs
  if op.length = len then
    let o ← decodeZku1Opening op
    return ⟨a, [m₀, m₁], w, o⟩
  else none

private def parse (bs : Bytes) : Option Proof :=
  match WireDec.tag "SLP1" bs with
  | none => none
  | some ((), s) =>
    if frame wordSize 1 s then
      match decodeHidden decodeWordAndProof s with
      | none => none
      | some (a, t) =>
        match WireDec.flag t with
        | some (n, u) => if n = mulCount then readRest a u else none
        | none => none
    else none

/-- Parse the full proof, then check canonical reserialization as in
SlabCircuitProof::from_wire_bytes. The size cap precedes every parser. -/
def decode (bs : Bytes) : Option Proof :=
  if bs.length > 16 * 1024 * 1024 then none else
  match parse bs with
  | none => none
  | some p => if p.shaped && encode p == bs then some p else none

theorem decode_wire {bs : Bytes} {p : Proof} (h : decode bs = some p) :
    bs.length ≤ 16 * 1024 * 1024 ∧ p.shaped = true ∧ encode p = bs := by
  unfold decode at h
  split at h
  · contradiction
  rename_i cap
  split at h
  · contradiction
  split at h
  · rename_i ok
    cases h
    exact ⟨Nat.le_of_not_gt cap, (Bool.and_eq_true_iff.mp ok).1,
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2⟩
  · contradiction

theorem decode_spec {bs : Bytes} {p : Proof} (h : decode bs = some p) :
    encode p = bs ∧ p.mulProofs.length = mulCount ∧ p.opening.profileId = 0 := by
  obtain ⟨_, hs, eq⟩ := decode_wire h
  unfold Proof.shaped at hs
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).1
  exact ⟨eq, beq_iff_eq.mp a, beq_iff_eq.mp b⟩

theorem decode_unique {bs cs : Bytes} {p : Proof}
    (h : decode bs = some p) (k : decode cs = some p) : bs = cs :=
  (decode_spec h).1.symm.trans (decode_spec k).1

theorem decode_bad_tag (bs : Bytes) (h : bs.take 8 ≠ tagWord "SLP1") :
    decode bs = none := by
  unfold decode
  split
  · rfl
  · unfold parse
    rw [WireDec.tag_eq_none "SLP1" bs h]

private theorem from_frame {α : Type} {n k : Nat} {d : Bytes → Option α}
    {s t : Bytes} {p : HiddenProofWire α} (h : readHidden n k d s = some (p, t)) :
    decodeHidden d s = some (p, t) := by
  unfold readHidden at h
  split at h
  · exact h
  · contradiction

/-- The sections consumed, in order. This recovers the actual shared
subdecoder results from the parse, independently of the re-encoding check.
The last length names the entire remaining input. -/
theorem decode_sections {bs : Bytes} {p : Proof} (h : decode bs = some p) :
    ∃ s t u v w x y z op m₀ m₁,
      WireDec.tag "SLP1" bs = some ((), s) ∧
      decodeHidden decodeWordAndProof s = some (p.andProof, t) ∧
      WireDec.flag t = some (2, u) ∧
      decodeHidden (decodeMultiplier ⟨0, by decide⟩) u = some (m₀, v) ∧
      decodeHidden (decodeMultiplier ⟨1, by decide⟩) v = some (m₁, w) ∧
      p.mulProofs = [m₀, m₁] ∧
      Dec.word w = some (0, x) ∧ Dec.word x = some (0, y) ∧
      decodeHidden decodeWiringProof y = some (p.wiringProof, z) ∧
      Dec.word z = some (op.length, op) ∧ decodeZku1Opening op = some p.opening := by
  unfold decode at h
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i q parsed
  split at h
  case isFalse => contradiction
  cases h
  unfold parse at parsed
  split at parsed
  · contradiction
  rename_i s tag
  split at parsed
  case isFalse => contradiction
  split at parsed
  · contradiction
  rename_i a t word
  split at parsed
  case h_2 => contradiction
  rename_i n u count
  split at parsed
  case isFalse => contradiction
  rename_i hn
  subst n
  unfold readRest at parsed
  obtain ⟨⟨m₀, v⟩, h₀, parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨m₁, w⟩, h₁, parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨shout, x⟩, hs, parsed⟩ := Option.bind_eq_some_iff.mp parsed
  cases shout with
  | succ => contradiction
  | zero =>
    obtain ⟨⟨arx, y⟩, ha, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    cases arx with
    | succ => contradiction
    | zero =>
      obtain ⟨⟨wiring, z⟩, hw, parsed⟩ := Option.bind_eq_some_iff.mp parsed
      obtain ⟨⟨len, op⟩, hl, parsed⟩ := Option.bind_eq_some_iff.mp parsed
      dsimp only at parsed
      split at parsed
      case isFalse => contradiction
      rename_i length
      obtain ⟨o, ho, parsed⟩ := Option.bind_eq_some_iff.mp parsed
      cases Option.some.inj parsed
      subst len
      exact ⟨s, t, u, v, w, x, y, z, op, m₀, m₁, tag, word, count,
        from_frame h₀, from_frame h₁, rfl, hs, ha, from_frame hw, hl, ho⟩

/-- The actual sequence of receiver kinds in the full-wire hiding mode. -/
theorem decode_runs {bs : Bytes} {p : Proof} (h : decode bs = some p) :
    p.runs.map Run.kind = [0, 1, 1, 3] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ms, _⟩ := decode_sections h
  rw [Proof.runs, ms]
  rfl

/-- Even a canonical Flow proof cannot be used as a word-only proof. -/
theorem word_only_rejects {bs : Bytes} {p : Proof} (h : decode bs = some p) :
    decodeSlabProofWire bs = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, tag, word, count, _⟩ := decode_sections h
  unfold decodeSlabProofWire
  split
  · rfl
  · simp only [tag, word, count]

#assert_std_axioms decode_wire decode_spec decode_unique decode_bad_tag decode_sections
  decode_runs word_only_rejects

end Dsig.Spine.FlowAdmissionCodec
