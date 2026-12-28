-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.KernelBountyLegSound
import PanZk.Zkvm.SemVmLinks
import Dsig.Compiler.SlabSupercompileTables
import Dsig.Compiler.SlabSupercompileCodec

/-!
# The frame read twice in ssq_kernel_improve

The sponge starts at a word pointer. The two decoders start at byte pointers.
The first nonzero read bounds the pointer in the real arena. The separate
length bound comes from the host's check on the two frames, in natural numbers.
No claim here that unrestricted machine words satisfy that host check.

The semantic consumer is the table proof originally written by opus55-kb-tables.
-/

namespace PanZk.Zkvm.KernelBountyLeg

open SemVmRegionsEmit SemVmRefine SemDsl SemBookWP SemVmState
open SemVmLinks (heapOf)
open SolanaSquared.Book
open SolanaSquared.MosaicLeg (Wire)
open MlDsaBook (wordByte wordByte_le8 w64_add)
open PanZk.Bushel.GuardedWallet (frame)
open PanZk.Bushel.PqSmartWallet (le le_length)
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

abbrev Arena := List (Word × Word)

def kernelLabel : Bytes := "solana-squared.kernel/v1".toUTF8.toList

def kernelMessage (bc rn : Bytes) : Bytes := frame kernelLabel ++ frame bc ++ frame rn

theorem kernelLabel_ok : Spelled kernelLabel = true ∧ kernelLabel.length = 24 := by decide +kernel

/-- The two terms in the host budget include both length words and the framed label. -/
theorem pair_sizes (a b c d signer : Nat)
    (room : 2 + ((a + b + 48) / 136 + 1) + ((c + d + 48) / 136 + 1) + signer ≤ 64) :
    (a + b + 48) / 136 + 1 ≤ 64 ∧ (c + d + 48) / 136 + 1 ≤ 64 := by omega

theorem header_in_arena {arena : Arena} {p : Nat} (small : p < 2 ^ 64)
    (head : wordFrom (heapOf arena) (w64 p) 0 = w64 24) : p < 2 * arena.length := by
  rw [wordFrom_tape _ small, Nat.add_zero] at head
  apply Nat.lt_of_not_ge
  intro far
  have z : heapOf arena (0#64 + w64 (p / 2)) = (0#64, 0#64) := by
    rw [heapOf, BitVec.zero_add, w64_toNat (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    rfl
  unfold tape MlDsaBook.wd at head
  rw [z] at head
  split at head <;> contradiction

theorem le_of_word (v : Word) : (List.range 8).map (wordByte v) = le 8 v.toNat := by
  apply List.ext_getElem (by simp [le_length])
  intro i h k
  have hi : i < 8 := by simpa using h
  rw [List.getElem_map, List.getElem_range, ← wordByte_le8 _ _ hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k, Option.getD_some]

/-- Bytes of the two payloads at their unaligned frame offsets. -/
def circuitPart (mem : Heap) (p a : Nat) := seg mem p 40 a
def orderPart (mem : Heap) (p a b : Nat) := seg mem p (40 + a + 8) b

theorem kernel_message_of_reads {mem : Heap} {p a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (head : tape mem p = w64 24)
    (label : seg mem p 8 24 = kernelLabel)
    (bc : tape mem (p + 4) = w64 a)
    (rn : wordOf mem p (40 + a) = w64 b) :
    seg mem p 0 (a + b + 48) = kernelMessage (circuitPart mem p a) (orderPart mem p a b) := by
  have start : seg mem p 0 8 = le 8 24 := by
    rw [show 0 = 8 * 0 from rfl, seg_aligned, Nat.add_zero, head, le_of_word]; rfl
  have size : seg mem p 32 8 = le 8 a := by
    rw [show 32 = 8 * 4 from rfl, seg_aligned, bc, le_of_word, w64_toNat ha]
  have last : seg mem p (40 + a) 8 = le 8 b := by
    rw [seg_wordOf, rn, le_of_word, w64_toNat hb]
  rw [show a + b + 48 = 8 + (24 + (8 + (a + (8 + b)))) by omega, seg_add, start,
    show 0 + 8 = 8 by decide, seg_add, label, show 8 + 24 = 32 by decide, seg_add, size,
    show 32 + 8 = 40 by decide, seg_add, seg_add, last]
  simp only [kernelMessage, circuitPart, orderPart, frame, kernelLabel_ok.2, seg_length, List.append_assoc]

/-- The actual entry fragment checks both lengths and returns the digest and
the two parser pointers for those same bytes. The supported arena budget is
in cells. The frame size is checked before truncating to a machine word. -/
theorem checkKernelFrame_bwp {book : SemBook} {K : BookContracts book} (h₂ : K 2 = sponge12C)
    {arena : Arena} (room : arena.length ≤ 16384)
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {sponge : SpongeRel}
    {w x y : Wire} (bw : w.id < n) (bx : x.id < n) (by' : y.id < n)
    {p a b : Nat} (vp : V w.id = w64 p) (va : V x.id = w64 a) (vb : V y.id = w64 b)
    (small : p < 2 ^ 64) (fits : (a + b + 48) / 136 + 1 ≤ 64) :
    SemBWP (heapOf arena) sponge (ContractCallOk K (heapOf arena)) V g true n es
      (checkKernelFrame w x y) (fun o m _ =>
        n ≤ m ∧ o.1.Lt m ∧ o.2.1.id < m ∧ o.2.2.id < m ∧ p < 2 * arena.length ∧
        8 * p + (a + b + 48) < 2 ^ 64 ∧
        V o.2.1.id = w64 (8 * p + 40) ∧ V o.2.2.id = w64 (8 * p + 40 + a + 8) ∧
        o.1.v V = frameDigest (kernelMessage (circuitPart (heapOf arena) p a) (orderPart (heapOf arena) p a b))) := by
  unfold checkKernelFrame
  dsimp only [lit, plus]
  mstep P hP
  refine (load_bwp (by widx)).step ?_
  intro top _ _ _ ⟨_, _, ht⟩
  mstep k hk
  mstep _u eq
  have head : wordFrom (heapOf arena) (w64 p) 0 = w64 24 := by rw [← vp, ← ht rfl, eq, hk]
  have here := header_in_arena small head
  rw [wordFrom_tape _ small, Nat.add_zero] at head
  have base : V P.id = w64 (8 * p) := by rw [hP, vp, shl3 (by omega)]
  mstep q hq
  refine (expectAligned_bwp "solana-squared.kernel/v1" (p := p+1) ?_ (by widx)
    (by rw [hq, vp, ← w64_add])).step ?_
  · have := kernelLabel_ok.2; unfold kernelLabel at this; omega
  intro _ _ _ _ ⟨_, tag⟩
  have label := spelled_seg (mem := heapOf arena) (p := p) kernelLabel_ok.1 (tag rfl)
  rw [kernelLabel_ok.2] at label
  mstep r hr
  refine (load_bwp (by widx)).step ?_
  intro asz _ _ _ ⟨_, _, hasz⟩
  mstep _u e1
  have bc := hasz rfl
  rw [hr, vp, ← w64_add, wordFrom_tape _ (by omega), Nat.add_zero, e1, va] at bc
  mstep code hcode
  mstep off hoff
  have vc : V code.id = w64 (8 * p + 40) := by rw [hcode, base, ← w64_add]
  have vo : V off.id = w64 (8 * p + (40 + a)) := by rw [hoff, vc, va, ← w64_add, Nat.add_assoc]
  refine (wordAt_bwp 0 (by widx)).step ?_
  intro bsz _ _ _ ⟨_, _, hbsz⟩
  mstep _u e2
  have rn : wordOf (heapOf arena) p (40 + a) = w64 b := by
    rw [← vb, ← e2]
    apply word_ext
    intro i hi
    rw [wordOf_bytes _ _ _ _ hi, hbsz rfl _ hi, vo, show w64 0 = 0#64 from rfl, BitVec.add_zero,
      framed_at _ (by omega)]
  mstep run hrun
  mstep ab hab
  mstep len hlen
  refine (hashFrame_bwp h₂ (by widx) (by widx)).step ?_
  intro dg _ _ _ ⟨_, bd, hd⟩
  refine .pure fun _ _ _ => ⟨by omega, bd, by widx, by widx, here, by omega, vc, ?_, ?_⟩
  · rw [hrun, vo, ← w64_add, ← Nat.add_assoc]
  · rw [hd rfl, hlen, hab, va, vb, ← w64_add, ← w64_add, vp, w64_toNat (by omega),
      msgBytes_tape _ (by omega), kernel_message_of_reads (by omega) (by omega) head label bc.symm rn]

open Dsig.Compiler.SlabCall (Circuit Def encodeRun)
open Dsig.Compiler.SlabSupercompileCodec (whole order)
open Dsig.Compiler.SlabSupercompileTables (control cheaper controlTables control_ok)
open Dsig.Compiler.SlabSupercompile (Same)

/-- Keep the decoded circuit, the input-source pairs and the definition order together.
The raw order reader discards the two redundant outputs of a product. Compare
the re-encoding as well before using a *canonical* order in the digest. -/
structure Decoded where
  code : SlabCircuit
  inputs : List (Nat × Nat)
  defs : List Def
  deriving DecidableEq

def Decoded.circuit (k : Decoded) : Circuit := ⟨k.code, []⟩
def Decoded.bc (k : Decoded) : Bytes := Slbc.specBytes k.code
def Decoded.rn (k : Decoded) : Bytes := Slbc.toL (encodeRun k.circuit k.inputs k.defs)

def decodeCanonical (bc rn : Bytes) : Option Decoded := do
  let c ← decodeSlabCircuitSlbc ⟨bc.toArray⟩
  let (ins, ds) ← whole order ⟨rn.toArray⟩
  let k : Decoded := ⟨c, ins, ds⟩
  if k.rn = rn then some k else none

theorem decoded_parts {bc rn : Bytes} {k : Decoded} (ok : decodeCanonical bc rn = some k) :
    k.code.FitsU32 ∧ bc = k.bc ∧ rn = k.rn ∧ whole order ⟨rn.toArray⟩ = some (k.inputs, k.defs) := by
  simp only [decodeCanonical, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨c, hc, ⟨ins, ds⟩, ho, rest⟩ := ok
  dsimp only at rest
  split at rest
  · next eq =>
    cases Option.some.inj rest
    obtain ⟨fit, code⟩ := decodeSlabCircuitSlbc_sound hc
    exact ⟨fit, by simpa [Slbc.toL, Decoded.bc] using code, eq.symm, ho⟩
  · contradiction

/-- The decoded representation used by the table proof and the bytes read
at the two cursors agree on canonical inputs. -/
theorem checkedDecoded_bwp {book : SemBook} {K : BookContracts book} (h₂ : K 2 = sponge12C)
    {arena : Arena} (room : arena.length ≤ 16384)
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {sponge : SpongeRel}
    {w x y : Wire} (bw : w.id < n) (bx : x.id < n) (by' : y.id < n)
    {p a b : Nat} (vp : V w.id = w64 p) (va : V x.id = w64 a) (vb : V y.id = w64 b)
    (small : p < 2 ^ 64) (fits : (a + b + 48) / 136 + 1 ≤ 64)
    {k : Decoded} (ok : decodeCanonical (circuitPart (heapOf arena) p a) (orderPart (heapOf arena) p a b) = some k) :
    SemBWP (heapOf arena) sponge (ContractCallOk K (heapOf arena)) V g true n es
      (checkKernelFrame w x y) (fun o m _ =>
        n ≤ m ∧ o.1.Lt m ∧ o.2.1.id < m ∧ o.2.2.id < m ∧ p < 2 * arena.length ∧
        8 * p + (a + b + 48) < 2 ^ 64 ∧
        V o.2.1.id = w64 (8 * p + 40) ∧ V o.2.2.id = w64 (8 * p + 40 + a + 8) ∧
        k.code.FitsU32 ∧ a = k.bc.length ∧ b = k.rn.length ∧
        o.1.v V = frameDigest (kernelMessage k.bc k.rn)) := by
  refine (checkKernelFrame_bwp h₂ room bw bx by' vp va vb small fits).weaken ?_
  intro o m _ _ ⟨l, bd, bc, br, hp, size, c, r, dig⟩
  obtain ⟨fit, hc, hr, _⟩ := decoded_parts ok
  rw [hc, hr] at dig
  exact ⟨l, bd, bc, br, hp, size, c, r, fit, by rw [← hc, circuitPart, seg_length],
    by rw [← hr, orderPart, seg_length], dig⟩

/-- A nonempty deletion example with three prompt words and an output. -/
def beforeDrop : Decoded := ⟨control.base, [(0,0),(1,1),(2,2)], [.row 4 0, .row 3 1]⟩
def afterDrop : Decoded := ⟨cheaper.base, beforeDrop.inputs, [.row 3 0]⟩

theorem drop_decodes :
    decodeCanonical beforeDrop.bc beforeDrop.rn = some beforeDrop ∧
    decodeCanonical afterDrop.bc afterDrop.rn = some afterDrop := by decide +kernel

#guard beforeDrop.circuit.runOkFast (fun _ => none) [0,1,2] beforeDrop.defs
#guard afterDrop.circuit.runOkFast (fun _ => none) [0,1,2] afterDrop.defs

/-- The decoded certificate actually transports witnesses between the two
nonempty byte strings. -/
theorem decoded_drop_same :
    ∃ c d, decodeCanonical beforeDrop.bc beforeDrop.rn = some c ∧
      decodeCanonical afterDrop.bc afterDrop.rn = some d ∧ controlTables.Ok c.circuit d.circuit ∧
      Same c.circuit d.circuit :=
  ⟨_, _, drop_decodes.1, drop_decodes.2, control_ok, control_ok.same⟩

#assert_std_axioms header_in_arena kernel_message_of_reads checkKernelFrame_bwp decoded_parts
  checkedDecoded_bwp drop_decodes decoded_drop_same

end PanZk.Zkvm.KernelBountyLeg
