-- SPDX-License-Identifier: Apache-2.0 OR MIT
import PanZk.Pool.Pool5JoinSplitEvmPortsQuarter

/-!
# The S03 transfer graph

The direct Pool5 transfer proves 2^16 word gates `a & b = c` over a table of
2^16 words. This file is the source of those gates.

* `glue` is the depth-16 JoinSplit glue circuit `quarterCompact logical`, the
  one whose rows `quarterCompact_sat_implies_valid` is about.
* `address` places its 6,176 words in the table. The first 860 keep their
  order in the ordinary block at `start`, except that the last sixteen words
  of each of three 256-word runs move behind the zero word and leave room for
  masks. Every other word is a lane of a Keccak checkpoint, and lives at the
  first cell that reads it.
* `rounds` are the chi rows of every Keccak round between two checkpoints of
  a port, `wordGates` the relocated glue rows, `copyGates` one equality for
  each checkpoint lane whose word lives elsewhere, `publicGates` the 44
  statement words and `zeroGate` the shared zero.

`encode` writes the part a prover or verifier cannot regenerate: constants,
`address`, the copies and the relocated rows, in the `DRGBOOL1` layout that
`dreggference-p3` parses in `p3_native_trace.rs`. `P3S03Graph.bin` beside
this file holds those bytes. The crate includes that file and pins its digest,
and `P3S03Pins` compares it with `encode` byte for byte on every build. The
executable `emit-p3-graphs` writes it.
-/
namespace Dreggference.Evm.P3S03Graph
set_option autoImplicit false
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabKeccak Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabDsl
open PanZk.Pool.Pool5JoinSplitEvm PanZk.Pool.Pool5JoinSplitEvm.Ports
open PanZk.Keccak.Keccak256Slab
open Dsig.Emit.MlDsa (keccakRC keccakRho)

def start := 49152
def copyAt := 53248
def publicAt := 53760
def gateCount := 65536
def portCount := kCount + evmJsTsSlots

/-- Keccak-256 ports run all 24 rounds. TurboSHAKE ports run the last 12. -/
def firstRound (p : Nat) : Nat := if p < kCount then 0 else 12

/-- Lane `j` of the state of port `p` before round `t`. -/
def cell (p t j : Nat) : Nat := 1024 * p + 32 * t + j

/-- Place of ordinary word `i`. -/
def ordinary (i : Nat) : Nat :=
  start + if i < 768 ∧ 240 ≤ i % 256 then 860 + 16 * (i / 256) + i % 16 else i

/-- Every checkpoint lane in port order: the glue word it carries and its
cell. A logical offset of 25 words is one round. -/
def checkpoints : List (Nat × Nat) :=
  (List.range portCount).flatMap fun p =>
    (quarterOffsets p).flatMap fun off =>
      (List.range 25).map fun j => (quarterIndex p off j, cell p (firstRound p + off / 25) j)

def address (i : Nat) : Nat :=
  if i ≤ zeroWord then ordinary i
  else match checkpoints.find? (·.1 == i) with
    | some c => c.2
    | none => 0

/-- A checkpoint lane away from its word's address, with that address. -/
def copies : List (Nat × Nat) :=
  (checkpoints.filter fun c => address c.1 != c.2).map fun c => (c.2, address c.1)

def toggle (acc : List (Nat × SlabShiftOp)) (t : Nat × SlabShiftOp) :=
  if t ∈ acc then acc.erase t else acc ++ [t]

/-- Drop pairs of equal terms. Their XOR is zero. -/
def cancel (ts : List (Nat × SlabShiftOp)) : List (Nat × SlabShiftOp) := ts.foldl toggle []

def moveLin (l : SlabLin) : SlabLin :=
  ⟨l.constWord, (cancel l.terms).map fun t => (address t.1, t.2)⟩

def moveRow (r : SlabAndRow) : SlabAndRow := ⟨moveLin r.a, moveLin r.b, moveLin r.c⟩

def glue : SlabCircuit := quarterCompact logical

def words : List SlabAndRow := glue.andRows.map moveRow

/-- Chi row of lane `i` for a state at `b ..< b + 25` whose successor is at
`b + 32 ..< b + 57`. -/
def roundRow (b : Nat) (rc : BitVec 64) (i : Nat) : SlabAndRow :=
  ⟨(bLin b ((i + 1) % 5 + 5 * (i / 5))).not, bLin b ((i + 2) % 5 + 5 * (i / 5)),
    ((bLin b i).xor (SlabLin.word (b + 32 + i))).xor (SlabLin.const (if i = 0 then rc else 0#64))⟩

/-- `w x = w y` as a gate with an all-ones left side. -/
def sameRow (x y : Nat) : SlabAndRow :=
  ⟨SlabLin.const (BitVec.allOnes 64), SlabLin.word x, SlabLin.word y⟩

def fixRow (x : Nat) (v : BitVec 64) : SlabAndRow :=
  ⟨SlabLin.const (BitVec.allOnes 64), SlabLin.word x, SlabLin.const v⟩

def rounds : List (Nat × SlabAndRow) :=
  (List.range portCount).flatMap fun p =>
    (List.range' (firstRound p) (24 - firstRound p)).flatMap fun t =>
      (List.range 25).map fun j => (cell p t j, roundRow (cell p t 0) (rcF t) j)

def wordGates : List (Nat × SlabAndRow) := words.zipIdx.map fun r => (start + r.2, r.1)

def copyGates : List (Nat × SlabAndRow) :=
  copies.zipIdx.map fun c => (copyAt + c.2, sameRow c.1.1 c.1.2)

def publicGates (pub : List (BitVec 64)) : List (Nat × SlabAndRow) :=
  pub.zipIdx.map fun v => (publicAt + v.2, fixRow (start + v.2) v.1)

def zeroGate : Nat × SlabAndRow := (publicAt + 44, fixRow (start + zeroWord) 0#64)

/-- Each nonzero gate with its index. All other gates are `0 & 0 = 0`. -/
def gates (pub : List (BitVec 64)) : List (Nat × SlabAndRow) :=
  rounds ++ wordGates ++ copyGates ++ publicGates pub ++ [zeroGate]

/-- The S03 relation on a table for a 44-word statement. -/
def Sat (pub : List (BitVec 64)) (table : Nat → BitVec 64) : Prop :=
  pub.length = 44 ∧ ∀ g ∈ gates pub, g.2.Sat table

/-! ## The pinned bytes -/

def pushU16LE (buf : ByteArray) (v : Nat) : ByteArray :=
  (buf.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat (v / 256 % 256))

def encodeSide (buf : ByteArray) (l : SlabLin) : ByteArray :=
  l.terms.foldl (fun acc t => ((pushU16LE acc t.1).push t.2.toPair.1).push t.2.toPair.2)
    ((pushU64LE buf l.constWord).push (UInt8.ofNat l.terms.length))

def encodeRow (buf : ByteArray) (r : SlabAndRow) : ByteArray :=
  encodeSide (encodeSide (encodeSide buf r.a) r.b) r.c

def encode : ByteArray :=
  let buf := "DRGBOOL1".toUTF8
  let buf := (List.range 24).foldl (fun acc t => pushU64LE acc (rcF t)) buf
  let buf := (List.range 25).foldl (fun acc l => acc.push (UInt8.ofNat (rhoOff l))) buf
  let buf := (List.range quarterWordCount).foldl (fun acc i => pushU16LE acc (address i)) buf
  let buf := copies.foldl (fun acc c => pushU16LE (pushU16LE acc c.1) c.2) buf
  words.foldl encodeRow buf

/-- Everything the fixed-width fields and the fixed gate ranges rely on. -/
def fits : Bool :=
  portCount == 48 && quarterWordCount == 6176 && copies.length == 384 &&
  glue.pubIoWords == List.range 44 && glue.mulRows.isEmpty && glue.shoutReads.isEmpty &&
  glue.blocks.isEmpty && words.length ≤ copyAt - start &&
  (List.range quarterWordCount).all (fun i => address i < 65536) &&
  ((List.range quarterWordCount).map address).eraseDups.length == quarterWordCount &&
  words.all fun r => [r.a, r.b, r.c].all fun l => l.terms.length < 256

open Lean Elab Command in
/-- Compare `encode` with the graph file the crate pins. -/
elab "#assert_pinned_graph " path:str : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let pinned ← IO.FS.readBinFile (dir / path.getString)
  let (ok, got) ← liftTermElabM <| unsafe do
    let ok ← Meta.evalExpr Bool (mkConst ``Bool) (mkConst ``fits)
    let got ← Meta.evalExpr ByteArray (mkConst ``ByteArray) (mkConst ``encode)
    pure (ok, got)
  unless ok do throwError "the S03 graph does not fit its layout"
  unless got.data == pinned.data do
    throwError "the S03 graph is {got.size} bytes and differs from the pinned {pinned.size}"

/-! ## What the gates say

Every table that satisfies the S03 gates for a statement carries a valid
JoinSplit for that statement. Nothing below evaluates the graph.
-/

theorem roundRow_sat_iff (w : Nat → BitVec 64) (b : Nat) (rc : BitVec 64) (i : Nat) :
    (roundRow b rc i).Sat w ↔ w (b + 32 + i) = keccakRoundBV rc (fun j => w (b + j)) i := by
  unfold SlabAndRow.Sat roundRow keccakRoundBV
  simp only [eval_not, eval_xor, eval_word, eval_const, bLin_eval]
  rw [BitVec.xor_comm (rhoPiLimb _ i) (w _)]
  exact chi_alg _ _ _ _

theorem sameRow_sat_iff (w : Nat → BitVec 64) (x y : Nat) : (sameRow x y).Sat w ↔ w x = w y := by
  unfold SlabAndRow.Sat sameRow
  rw [eval_const, eval_word, eval_word, BitVec.allOnes_and, BitVec.xor_eq_zero_iff]

theorem fixRow_sat_iff (w : Nat → BitVec 64) (x : Nat) (v : BitVec 64) :
    (fixRow x v).Sat w ↔ w x = v := by
  unfold SlabAndRow.Sat fixRow
  rw [eval_const, eval_word, eval_const, BitVec.allOnes_and, BitVec.xor_eq_zero_iff]

private theorem termsXor_pair (w : Nat → BitVec 64) (t : Nat × SlabShiftOp)
    (ts : List (Nat × SlabShiftOp)) :
    termsXor w (t :: ts) = t.2.eval (w t.1) ^^^ termsXor w ts :=
  termsXor_cons w t.1 t.2 ts

private theorem xor_cancel_right (a b : BitVec 64) : (a ^^^ b) ^^^ a = b := by
  rw [BitVec.xor_comm a b, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem termsXor_erase (w : Nat → BitVec 64) (t : Nat × SlabShiftOp)
    (ts : List (Nat × SlabShiftOp)) (h : t ∈ ts) :
    termsXor w (ts.erase t) = termsXor w ts ^^^ t.2.eval (w t.1) := by
  induction ts with
  | nil => cases h
  | cons s ts ih =>
    rw [List.erase_cons]
    by_cases e : s = t
    · subst e
      rw [ite_eq_left (by simp), termsXor_pair, xor_cancel_right]
    · rw [ite_eq_right (by simpa using e), termsXor_pair, termsXor_pair,
        ih ((List.mem_cons.1 h).resolve_left (Ne.symm e)), BitVec.xor_assoc]

theorem termsXor_toggle (w : Nat → BitVec 64) (acc : List (Nat × SlabShiftOp))
    (t : Nat × SlabShiftOp) :
    termsXor w (toggle acc t) = termsXor w acc ^^^ t.2.eval (w t.1) := by
  unfold toggle
  split
  · exact termsXor_erase w t acc ‹_›
  · rw [termsXor_append, termsXor_pair, termsXor_nil, BitVec.xor_zero]

theorem termsXor_cancel (w : Nat → BitVec 64) (ts : List (Nat × SlabShiftOp)) :
    termsXor w (cancel ts) = termsXor w ts := by
  have all : ∀ acc, termsXor w (ts.foldl toggle acc) = termsXor w acc ^^^ termsXor w ts := by
    induction ts with
    | nil => intro acc; rw [List.foldl_nil, termsXor_nil, BitVec.xor_zero]
    | cons t ts ih =>
      intro acc
      rw [List.foldl_cons, ih, termsXor_toggle, termsXor_pair, BitVec.xor_assoc]
  rw [cancel, all, termsXor_nil, BitVec.zero_xor]

theorem termsXor_move (w : Nat → BitVec 64) (f : Nat → Nat) (ts : List (Nat × SlabShiftOp)) :
    termsXor w (ts.map fun t => (f t.1, t.2)) = termsXor (w ∘ f) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons, termsXor_cons, termsXor_pair, ih]; rfl

theorem moveLin_eval (l : SlabLin) (w : Nat → BitVec 64) :
    (moveLin l).eval w = l.eval (w ∘ address) := by
  rw [eval_eq, eval_eq, moveLin, termsXor_move, termsXor_cancel]

theorem moveRow_sat_iff (r : SlabAndRow) (w : Nat → BitVec 64) :
    (moveRow r).Sat w ↔ r.Sat (w ∘ address) := by
  simp only [SlabAndRow.Sat, moveRow, moveLin_eval]

theorem checkpoint_mem {p off j : Nat} (hp : p < portCount) (ho : off ∈ quarterOffsets p)
    (hj : j < 25) :
    (quarterIndex p off j, cell p (firstRound p + off / 25) j) ∈ checkpoints :=
  List.mem_flatMap.2 ⟨p, List.mem_range.2 hp, List.mem_flatMap.2 ⟨off, ho,
    List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩⟩

private theorem indexed {α : Type} {l : List α} {x : α} (h : x ∈ l) : ∃ i, (x, i) ∈ l.zipIdx := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  exact ⟨i, List.mk_mem_zipIdx_iff_getElem?.2 hi⟩

variable {pub : List (BitVec 64)} {table : Nat → BitVec 64}

/-- A checkpoint lane holds the word it carries. -/
theorem Sat.checkpoint (h : Sat pub table) {c : Nat × Nat} (hc : c ∈ checkpoints) :
    table (address c.1) = table c.2 := by
  by_cases e : address c.1 = c.2
  · rw [e]
  · have hm : (c.2, address c.1) ∈ copies :=
      List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simpa using e⟩, rfl⟩
    obtain ⟨i, hi⟩ := indexed hm
    have hg : (copyAt + i, sameRow c.2 (address c.1)) ∈ gates pub := by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      exact List.mem_map.2 ⟨_, hi, rfl⟩
    exact ((sameRow_sat_iff table _ _).1 (h.2 _ hg)).symm

/-- One Keccak round between adjacent states of a port. -/
theorem Sat.round (h : Sat pub table) {p t j : Nat} (hp : p < portCount)
    (ht0 : firstRound p ≤ t) (ht : t < 24) (hj : j < 25) :
    table (cell p (t + 1) j) = keccakRoundBV (rcF t) (fun i => table (cell p t i)) j := by
  have hg : (cell p t j, roundRow (cell p t 0) (rcF t) j) ∈ gates pub := by
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ ?_)))
    exact List.mem_flatMap.2 ⟨p, List.mem_range.2 hp, List.mem_flatMap.2 ⟨t,
      List.mem_range'_1.2 ⟨ht0, by omega⟩, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩⟩
  have hr := (roundRow_sat_iff table _ _ _).1 (h.2 _ hg)
  have e : cell p t 0 + 32 + j = cell p (t + 1) j := by unfold cell; omega
  have f : (fun i => table (cell p t 0 + i)) = fun i => table (cell p t i) := by
    funext i
    congr 1
  rwa [e, f] at hr

def roundsFrom (t n : Nat) (v : Nat → BitVec 64) : Nat → BitVec 64 :=
  (List.range n).foldl (fun st k => keccakRoundBV (rcF (t + k)) st) v

theorem roundsFrom_congr (t n : Nat) {a b : Nat → BitVec 64} (h : ∀ j, j < 25 → a j = b j)
    (i : Nat) (hi : i < 25) : roundsFrom t n a i = roundsFrom t n b i := by
  induction n generalizing i with
  | zero => exact h i hi
  | succ n ih =>
    unfold roundsFrom at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    exact keccakRoundBV_congr _ ih i

theorem Sat.rounds (h : Sat pub table) {p t : Nat} (hp : p < portCount)
    (ht0 : firstRound p ≤ t) (n : Nat) (ht : t + n ≤ 24) (j : Nat) (hj : j < 25) :
    table (cell p (t + n) j) = roundsFrom t n (fun i => table (cell p t i)) j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have step := h.round hp (show firstRound p ≤ t + n by omega) (show t + n < 24 by omega) hj
    rw [show t + (n + 1) = t + n + 1 by omega, step]
    unfold roundsFrom
    rw [List.range_succ, List.foldl_append]
    exact keccakRoundBV_congr _ (fun i hi => ih (by omega) i hi) j

/-- Six rounds between adjacent checkpoints, read through `address`. -/
theorem Sat.six (h : Sat pub table) {s a : Nat} (hs : s < portCount)
    (ha : a ∈ quarterOffsets s) (hb : a + 150 ∈ quarterOffsets s) (j : Nat) (hj : j < 25) :
    (table ∘ address) (quarterIndex s (a + 150) j) =
      sixRounds (firstRound s + a / 25) (fun i => (table ∘ address) (quarterIndex s a i)) j := by
  have top : firstRound s + a / 25 + 6 ≤ 24 := by
    unfold quarterOffsets at hb
    unfold firstRound
    by_cases hk : s < kCount
    · rw [ite_eq_left hk] at hb ⊢
      simp at hb
      omega
    · rw [ite_eq_right hk] at hb ⊢
      simp at hb
      omega
  have dst := h.checkpoint (checkpoint_mem hs hb hj)
  have src : ∀ i, i < 25 → table (cell s (firstRound s + a / 25) i) =
      (table ∘ address) (quarterIndex s a i) :=
    fun i hi => (h.checkpoint (checkpoint_mem hs ha hi)).symm
  have e : firstRound s + (a + 150) / 25 = firstRound s + a / 25 + 6 := by omega
  show table (address (quarterIndex s (a + 150) j)) = _
  rw [dst]
  show table (cell s (firstRound s + (a + 150) / 25) j) = _
  rw [e, h.rounds hs (Nat.le_add_right _ _) 6 top j hj]
  exact roundsFrom_congr _ 6 src j hj

theorem Sat.quarter (h : Sat pub table) : QuarterEquations (table ∘ address) := by
  intro s hs
  by_cases hk : s < kCount
  · have f : firstRound s = 0 := ite_eq_left hk
    have m : ∀ a, a ∈ [0, 150, 300, 450, 600] → a ∈ quarterOffsets s := by
      intro a ha
      unfold quarterOffsets
      rwa [ite_eq_left hk]
    have s0 := h.six hs (m 0 (by simp)) (m 150 (by simp))
    have s1 := h.six hs (m 150 (by simp)) (m 300 (by simp))
    have s2 := h.six hs (m 300 (by simp)) (m 450 (by simp))
    have s3 := h.six hs (m 450 (by simp)) (m 600 (by simp))
    rw [f] at s0 s1 s2 s3
    simp only [ite_eq_left hk]
    exact ⟨⟨s0, s1⟩, ⟨s2, s3⟩⟩
  · have f : firstRound s = 12 := ite_eq_right hk
    have m : ∀ a, a ∈ [0, 150, 300] → a ∈ quarterOffsets s := by
      intro a ha
      unfold quarterOffsets
      rwa [ite_eq_right hk]
    have s0 := h.six hs (m 0 (by simp)) (m 150 (by simp))
    have s1 := h.six hs (m 150 (by simp)) (m 300 (by simp))
    rw [f] at s0 s1
    simp only [ite_eq_right hk]
    exact ⟨s0, s1⟩

theorem logical_pub : logical.pubIoWords = List.range 44 := by
  simp only [logical, SlabM.build, SlabSt.toCircuit, pool5JoinSplitEvmM, SlabM.run_bind,
    pool5JoinSplitEvmBody_pubIoRev]
  decide +kernel

/-- The JoinSplit glue has no multiplication rows. The kernel reads the
builder's multiplication list without building the rows. -/
theorem logical_mul : logical.mulRows = [] := by decide +kernel

theorem glue_pub : glue.pubIoWords = List.range 44 := by
  simp only [glue, quarterCompact, compact, logical_pub]
  decide +kernel

theorem address_pub {k : Nat} (hk : k < 44) : address k = start + k := by
  unfold address ordinary zeroWord
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]

/-- The glue circuit holds on the table read through `address`. -/
theorem Sat.circuit (h : Sat pub table) : glue.Sat pub (table ∘ address) := by
  refine ⟨by rw [glue_pub, List.length_range]; exact h.1, ?_, ?_, ?_, ?_⟩
  · intro k hk hkw
    have k44 : k < 44 := h.1 ▸ hk
    have e : ∀ (l : List Nat) (hl : k < l.length), l = List.range 44 → l[k] = k := by
      intro l hl hr
      subst hr
      exact List.getElem_range _
    have hg : (publicAt + k, fixRow (start + k) (pub[k]'hk)) ∈ gates pub := by
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      exact List.mem_map.2 ⟨(pub[k]'hk, k),
        List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk), rfl⟩
    rw [Function.comp_apply, e _ hkw glue_pub, address_pub k44]
    exact (fixRow_sat_iff table _ _).1 (h.2 _ hg)
  · intro r hr
    have hr' : r ∈ glue.andRows := by simpa [SlabCircuit.allAndRows, glue, quarterCompact, compact] using hr
    obtain ⟨i, hi⟩ := indexed (List.mem_map_of_mem (f := moveRow) hr')
    have hg : (start + i, moveRow r) ∈ gates pub := by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ ?_)))
      exact List.mem_map.2 ⟨_, hi, rfl⟩
    exact (moveRow_sat_iff r table).1 (h.2 _ hg)
  · intro r hr
    simp only [glue, quarterCompact, compact, logical_mul, List.map_nil, List.not_mem_nil] at hr
  · intro r hr
    simp [SlabCircuit.allShoutReads, glue, quarterCompact, compact] at hr

/-- **A table that satisfies every S03 gate for a statement carries a valid
depth-16 JoinSplit for it, whose two input openings are words of that table.**
The statement words are the eleven public values in order. Glue word `i` is
table word `address i`, and the inputs start at glue words 48 and 400. Each
input of `V` is a `ValidEvmJsInput`: a real one opens a leaf below `4 ^ depth`
of the pool root, and a dummy one has value zero and an index word with bit
63 set (`hdummyZero`, `hdummyIdx`), so the nullifier it publishes is that of
no tree slot. The proof uses the glue soundness theorem of the JoinSplit
circuit and the six-round checks that the `rounds` gates give for each
port. -/
theorem valid
    (poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient memoHash :
      List (BitVec 64))
    (h1 : poolScope.length = 4) (h2 : poolRoot.length = 4) (h3 : nf0.length = 4)
    (h4 : nf1.length = 4) (h5 : cmOut0.length = 4) (h6 : cmOut1.length = 4)
    (h7 : cmOut2.length = 4) (h8 : pubAsset.length = 4) (h9 : pubOut.length = 4)
    (h10 : recipient.length = 4) (table : Nat → BitVec 64)
    (h : Sat (mkEvmJsPubIo poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut
      recipient memoHash) table) :
    ∃ V : ValidPool5JoinSplitEvm depth poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2
      pubAsset pubOut recipient memoHash,
      EvmJsInputAt (table ∘ address) 48 V.in0 ∧ EvmJsInputAt (table ∘ address) 400 V.in1 :=
  quarterCompact_sat_implies_valid poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset
    pubOut recipient memoHash h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (table ∘ address) h.quarter h.circuit

end Dreggference.Evm.P3S03Graph

open Dreggference.Evm.P3S03Graph in
#assert_std_axioms valid Sat.quarter Sat.circuit
