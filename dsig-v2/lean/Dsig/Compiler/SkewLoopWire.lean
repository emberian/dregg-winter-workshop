-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SkewLoop
import Dsig.Compiler.SlabMask
import Dsig.Compiler.SlabBlock
import Dsig.Compiler.SlabCircuitCodec
import Dsig.Compiler.MosaicVk

/-!
# Static SKWMOSK1 encoding for direct loop regions

A frame contributes one direct segment. The logical circuit sees only active
lanes. Rust also checks unused lanes up to the next power of two, so the
physical circuit substitutes the active wire for literal terms and checks
the all-zero lane at registration. The carried constants are shared by the
two ports. The active column is the constant one.
On an edge to the loop header a separate continuation bit permits a cut
between proofs. The verifier pins it to zero exactly on the final lane.
-/
namespace Dsig.Compiler.SkewLoop.Wire

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SkewMosaic

set_option autoImplicit false

/-- Replace a literal by a linear form of the active bit. A rotated signed
shift broadcasts bit 0 over a run. Scattered literals use one shift per set
bit. The equality check permits either representation. -/
private def literal (c : Word) : List SlabShiftOp :=
  if c = 0 then [] else
  match MaskCode.ofBits? c with
  | some m => [.rsm 1 63 m]
  | none => ((List.range 64).filter c.getLsbD).map fun i => .sll i.toUInt8

private def gate (a : Nat) (x : SlabLin) : SlabLin :=
  let ops := literal x.constWord
  if ops.foldl (fun t op => t ^^^ op.eval 1#64) 0#64 = x.constWord then
    ⟨0#64, ops.map (fun op => (a, op)) ++ x.terms⟩
  else x

private theorem gate_eval {a : Nat} {w : Lane} (h : w a = 1#64) (x : SlabLin) :
    (gate a x).eval w = x.eval w := by
  unfold gate
  dsimp only
  split
  · rename_i he
    simp only [SlabLin.eval, List.foldl_append, List.foldl_map, h, he]
  · rfl

private def gateRow (a : Nat) (r : SlabAndRow) : SlabAndRow :=
  ⟨gate a r.a, gate a r.b, gate a r.c⟩

private theorem gateRow_iff {a : Nat} {w : Lane} (h : w a = 1#64) (r : SlabAndRow) :
    (gateRow a r).Sat w ↔ r.Sat w := by
  simp only [SlabAndRow.Sat, gateRow, gate_eval h]

private def gateMul (a : Nat) (r : SlabMul64Row) : SlabMul64Row :=
  ⟨gate a r.lhs, gate a r.rhs, gate a r.lo, gate a r.hi⟩

private theorem gateMul_iff {a : Nat} {w : Lane} (h : w a = 1#64) (r : SlabMul64Row) :
    (gateMul a r).Sat w ↔ r.Sat w := by
  simp only [SlabMul64Row.Sat, gateMul, gate_eval h]

/-- A direct segment covers the whole lane. The three PC constants are
carried in every continuation. Pin zero and twice the active bit locally too. -/
def padded (m : Nat) (c : SlabCircuit) (reserve : Nat := 0) : SlabCircuit :=
  { c with
    numWords := 2 ^ ((c.numWords + reserve - 1).log2 + 1)
    andRows := SlabAndRow.eqLin (.word m) .zero ::
      SlabAndRow.eqLin (.word (m + 2)) (.shift (m + 1) (.sll 1)) ::
      c.andRows.map (gateRow (m + 1))
    mulRows := c.mulRows.map (gateMul (m + 1)) }

open Dsig.Compiler.SlabGadgets in
/-- On an active lane with the registered continuation, the physical slab
accepts exactly the witnesses of the logical region. -/
theorem padded_sat_iff {m : Nat} {w : Lane} (h0 : w m = 0#64)
    (h1 : w (m + 1) = 1#64) (h2 : w (m + 2) = 2#64) (c : SlabCircuit) (pub : Words) (reserve : Nat) :
    (padded m c reserve).Sat pub w ↔ c.Sat pub w := by
  have z : (SlabAndRow.eqLin (.word m) .zero).Sat w := by
    rw [eqLin_sat_iff, eval_word, eval_zero, h0]
  have t : (SlabAndRow.eqLin (.word (m + 2)) (.shift (m + 1) (.sll 1))).Sat w := by
    rw [eqLin_sat_iff, eval_word, eval_shift, h1, h2]
    rfl
  simp only [SlabCircuit.Sat, padded, SlabCircuit.allAndRows, SlabCircuit.allShoutReads,
    forall_mem_append', List.forall_mem_cons, List.forall_mem_map, z, t, true_and, gateRow_iff h1, gateMul_iff h1]

#assert_std_axioms padded_sat_iff

def counts (ns : List Nat) : ByteArray :=
  ns.foldl (fun b n => pushU64LE b (.ofNat 64 n)) .empty

def sized (bytes : ByteArray) : ByteArray := counts [bytes.size] ++ bytes

private def indices (ns : List Nat) : ByteArray := counts (ns.length :: ns)


/-- The arithmetic rows on a direct lane, with no lookups or blocks. -/
def holds (c : SlabCircuit) (w : Lane) : Bool :=
  c.andRows.all (fun r => ((r.a.eval w &&& r.b.eval w) == r.c.eval w)) &&
  c.mulRows.all (fun r => (r.lhs.eval w).toNat * (r.rhs.eval w).toNat ==
    (r.lo.eval w).toNat + 2^64 * (r.hi.eval w).toNat)

theorem holds_iff {c : SlabCircuit} (hp : c.pubIoWords = []) (hb : c.blocks = [])
    (hr : c.shoutReads = []) (w : Lane) : holds c w = true ↔ c.Sat [] w := by
  simp [holds, SlabCircuit.Sat, SlabCircuit.allAndRows, SlabCircuit.allShoutReads,
    hp, hb, hr, SlabAndRow.Sat, SlabMul64Row.Sat]

/-- Edges to the header can end a segment. Reserve a separate bit after
the five frame columns on those edges. Exit always terminates the run. -/
def physical (r : Region) :=
  let m := r.circuit.numWords - 5
  padded m r.circuit (if r.exit.head? == some (m + 1) then 1 else 0)

/-- Projecting an active padded lane back to its logical slab preserves satisfaction. -/
theorem physical_iff {c : SlabCircuit} {n a b : Nat} {p t : Word} {x : Words} {w : Lane}
    (hx : point p t x = (frame n c a b).entry.map w) :
    (physical (frame n c a b)).Sat [] w ↔ (frame n c a b).circuit.Sat [] w := by
  simp only [point, frame, List.cons_append, List.nil_append, List.map_cons, List.cons.injEq] at hx
  obtain ⟨_, _, h0, h1, h2, _⟩ := hx
  exact padded_sat_iff h0.symm h1.symm h2.symm _ _ _

private def encodeRegion (arity tier src dst : Nat) (r : Region) : Except String ByteArray := do
  let m := r.circuit.numWords - 5
  unless 5 ≤ r.circuit.numWords && r.circuit.numWords ≤ 2^24 &&
      r.circuit.pubIoWords.isEmpty && r.circuit.blocks.isEmpty &&
      r.circuit.shoutTables.isEmpty && r.circuit.shoutReads.isEmpty &&
      r.reads.isEmpty && r.cells.isEmpty && r.stores.isEmpty && r.shifts.isEmpty &&
      r.spans.isEmpty && r.calls.isEmpty do
    throw "expected a direct arithmetic frame within the SkewMosaic word limit"
  unless r.entry.length == arity && r.exit.length == arity &&
      r.entry.take 5 == [m+src, m+3, m, m+1, m+2] &&
      r.exit.take 5 == [m+dst, m+4, m, m+1, m+2] &&
      (r.entry.drop 5 ++ r.exit.drop 5).all (· < m) do
    throw "malformed loop continuation"
  let c := physical r
  unless c.numWords ≤ 2^24 && decide c.FitsU32 && decide c.WF && holds c (fun _ => 0) do
    throw "invalid direct SLBC or nonzero inactive row"
  return counts [tier] ++ sized (encodeSlabCircuitSlbc c) ++
    counts [1, c.numWords, 0, m + 1, if tier == 2 then m else m + 5] ++
    indices r.entry ++ indices r.exit ++ counts [0]

/-- Serialize a compiled three-region book once, independently of any invocation. -/
def key (B : SkewMosaicBook) : Except String ByteArray := do
  let [i] := B.fastRegions | throw "expected one entry region"
  let [b] := B.baseRegions | throw "expected one loop body region"
  let s := B.schema
  unless s.pc == 0 && s.clock == 1 && s.text.isEmpty && s.rodata.isEmpty &&
      s.continuationArity < 2^32 do throw "unsupported loop schema"
  let a := s.continuationArity
  return "SKWMOSK1".toUTF8 ++ counts [a, s.pc, s.clock, 0, 0, 3] ++
    (← encodeRegion a 0 0 1 i) ++ (← encodeRegion a 1 1 1 b) ++
    (← encodeRegion a 2 1 2 B.fallbackRegion)

/-- The domain separator used by the Rust book loader. -/
def digest (bytes : ByteArray) : ByteArray :=
  ByteArray.mk (Dsig.Emit.turboShake256List
    (MosaicVk.ssqGbfStructTag ++ bytes.data.toList) 0x1F 32).toArray

#assert_std_axioms holds_iff physical_iff

end Dsig.Compiler.SkewLoop.Wire
