import Dsig.Compiler.SlabCircuit
import Dsig.Curves.Sha256Arx
import Dsig.Curves.Sha512Arx

/-!
# `Dsig.Compiler.SlabArx` — slab circuits with batched add-rotate-xor blocks

A `SlabArxCircuit` is a `SlabCircuit` (`base`) together with `ArxBlock`s: each block names an
`Arx.Prog` and, per instance, the witness words holding the program's inputs and outputs. A
`w`-bit register is the low `w` bits of its 64-bit witness word (for `w = 32` the low half, as
`PanZk.Passkey.Sha256Slab.u` reads a 32-bit value); nothing constrains the other bits.

`SlabArxCircuit.Sat pubIo w` is `base.Sat pubIo w` and, for every block and instance, the output
words' low bits are `prog.eval` of the input words' low bits (`ArxBlock.Sat`). It is a wrapper, so
every proof about `SlabCircuit.Sat` stands as it is.

## What the prover enforces, and who discharges it

`dsig_slab::slab_circuit` runs one `ArxCo` per block (`dsig_slab::arx`) over a segment holding,
per instance, the input words, the advice words and the output words, and a `Wiring` equality
between each input and output slot word and the low `width` bits of its witness word. Together
these state, per instance, `Arx.Rel prog inp adv out` for the instance's witness words `inp`,
`out` and some committed `adv`. `ArxBlock.sat_of_rel` turns that into `ArxBlock.Sat`
(by `Arx.rel_sound`); the PIOP soundness of `ArxCo` and `Wiring` is the Rust side's argument and
is not stated here. `ArxBlock.rel_of_sat` is the converse: a satisfying witness has advice.

Consumers replace a row-by-row hash circuit's soundness lemma by `sha256_sound` (the `u (w i)`
shape of `PanZk.Passkey.Sha256Slab.compressRows_sound`, with `u x = UInt32.ofBitVec
(x.setWidth 32)` spelled out) or `sha512_sound`.

## Encoding (`SLAX` v1), as `LoadedSlabCircuit::from_slax_bytes` reads it

Little-endian `u32`s:

    "SLAX"  u32 1  u32 n  <n bytes: encodeSlabCircuitSlbc base>  u32 blocks
    per block:     u32 m  <m bytes: Arx.encode prog>  u32 instances
    per instance:  u32 input word  (prog.inputs times)  u32 output word  (prog.outputs.length times)

The width is the program's (inside its `ARXP` bytes). The statement a proof binds is the digest of
all of these bytes, so it covers the blocks.
-/

namespace Dsig.Compiler.SlabArx

open Dsig.Compiler.SlabCircuit (SlabCircuit encodeSlabCircuitSlbc)
open Dsig.Emit.RealCrypto (sha256Compress)

set_option autoImplicit false

/-- One program run on several instances; instance `x` reads its inputs from words `x.1` and
writes its outputs to words `x.2`. -/
structure ArxBlock where
  width : Nat
  prog : Arx.Prog width
  instances : List (List Nat × List Nat)

/-- The `width`-bit register a witness word carries: its low `width` bits. -/
def low (width : Nat) (w : Nat → BitVec 64) (i : Nat) : BitVec width := (w i).setWidth width

def ArxBlock.Sat (b : ArxBlock) (w : Nat → BitVec 64) : Prop :=
  ∀ x ∈ b.instances, x.2.map (low b.width w) = b.prog.eval (x.1.map (low b.width w))

/-- What the loader accepts: width 32 or 64, a well-formed program, and per instance one word
below `numWords` for each input and each output. -/
def ArxBlock.WF (numWords : Nat) (b : ArxBlock) : Prop :=
  (b.width = 32 ∨ b.width = 64) ∧ b.prog.WF ∧
    ∀ x ∈ b.instances, x.1.length = b.prog.inputs ∧ x.2.length = b.prog.outputs.length ∧
      ∀ i ∈ x.1 ++ x.2, i < numWords

structure SlabArxCircuit where
  base : SlabCircuit
  arx : List ArxBlock

def SlabArxCircuit.Sat (c : SlabArxCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : Prop :=
  c.base.Sat pubIo w ∧ ∀ b ∈ c.arx, b.Sat w

def SlabArxCircuit.WF (c : SlabArxCircuit) : Prop := ∀ b ∈ c.arx, b.WF c.base.numWords

/-! ## The relation the coprocessor enforces -/

/-- **From the coprocessor's relation to `Sat`.** If every instance's input and output words are
in `Arx.Rel` with some advice (what `ArxCo` and the wiring enforce), the block is satisfied. -/
theorem ArxBlock.sat_of_rel (b : ArxBlock) (w : Nat → BitVec 64)
    (h : ∀ x ∈ b.instances, ∃ adv, Arx.Rel b.prog (x.1.map (low b.width w)) adv (x.2.map (low b.width w))) :
    b.Sat w := by
  intro x hx
  obtain ⟨adv, hr⟩ := h x hx
  exact Arx.rel_sound _ _ _ _ hr

/-- **Completeness.** A satisfying witness has advice: the honest advice of each instance. -/
theorem ArxBlock.rel_of_sat (b : ArxBlock) (w : Nat → BitVec 64) (h : b.Sat w)
    (hlen : ∀ x ∈ b.instances, x.1.length = b.prog.inputs) :
    ∀ x ∈ b.instances, Arx.Rel b.prog (x.1.map (low b.width w))
      (b.prog.advice (x.1.map (low b.width w))) (x.2.map (low b.width w)) := by
  intro x hx
  rw [h x hx]
  exact Arx.honest_rel _ _ (by rw [List.length_map]; exact hlen x hx)

/-! ## Hash blocks: what a consumer reads off -/

/-- **SHA-256 blocks.** In a satisfied block of `Sha256Arx.prog`, an instance whose input words
carry `H` (words `0 .. 7`) and `M` (words `8 .. 23`) as their low halves has output words whose
low halves are `sha256Compress H M`. -/
theorem sha256_sound (insts : List (List Nat × List Nat)) (w : Nat → BitVec 64)
    (h : (ArxBlock.mk 32 Dsig.Curves.Sha256Arx.prog insts).Sat w) (x : List Nat × List Nat) (hx : x ∈ insts)
    (H : Vector UInt32 8) (M : Vector UInt32 16) (hin : x.1.length = 24)
    (hH : ∀ (i : Nat) (_ : i < 8), UInt32.ofBitVec ((w (x.1.getD i 0)).setWidth 32) = H[i])
    (hM : ∀ (j : Nat) (_ : j < 16), UInt32.ofBitVec ((w (x.1.getD (8 + j) 0)).setWidth 32) = M[j]) :
    ∀ (i : Nat) (hi : i < 8), UInt32.ofBitVec ((w (x.2.getD i 0)).setWidth 32) = (sha256Compress H M)[i] := by
  have hs := h x hx
  have hinp : x.1.map (low 32 w) = H.toList.map UInt32.toBitVec ++ M.toList.map UInt32.toBitVec := by
    apply List.ext_getElem (by simp [hin])
    intro n h1 h2
    have hn : n < 24 := by simpa [hin] using h1
    have hx1 : x.1.getD n 0 = x.1[n]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [List.getElem_map]
    by_cases hn8 : n < 8
    · rw [List.getElem_append_left (by simpa using hn8), List.getElem_map, Vector.getElem_toList]
      have := congrArg UInt32.toBitVec (hH n hn8)
      rw [← hx1]; exact this
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, Vector.getElem_toList]
      have := congrArg UInt32.toBitVec (hM (n - 8) (by omega))
      simp only [List.length_map, Vector.length_toList]
      rw [show 8 + (n - 8) = n by omega] at this
      rw [← hx1]; exact this
  rw [hinp, Dsig.Curves.Sha256Arx.prog_eval] at hs
  intro i hi
  have hlen : x.2.length = 8 := by simpa using congrArg List.length hs
  have := congrArg (fun l => l.getD i 0) hs
  simp only at this
  rw [Dsig.Curves.Sha256Arx.getD_vec_toBitVec _ _ hi, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some] at this
  apply UInt32.toBitVec_inj.1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact this

/-- **SHA-512 blocks.** In a satisfied block of `Sha512Arx.prog`, an instance's output words are
`Sha512.compress` of its first eight input words (the state) and the next sixteen (the block). -/
theorem sha512_sound (insts : List (List Nat × List Nat)) (w : Nat → BitVec 64)
    (h : (ArxBlock.mk 64 Dsig.Curves.Sha512Arx.prog insts).Sat w) (x : List Nat × List Nat) (hx : x ∈ insts)
    (hin : x.1.length = 24) :
    x.2.map w = Dsig.Curves.Sha512.compress ((x.1.take 8).map w) ((x.1.drop 8).map w) := by
  have hs := h x hx
  have hl : ∀ l : List Nat, l.map (low 64 w) = l.map w := fun l => by
    apply List.map_congr_left; intro i _; simp [low]
  simp only [hl] at hs
  rw [hs]
  have e : x.1.map w = (x.1.take 8).map w ++ (x.1.drop 8).map w := by
    rw [← List.map_append, List.take_append_drop]
  rw [e]
  exact Dsig.Curves.Sha512Arx.prog_eval _ _ (by simp [hin]) (by simp [hin])

/-! ## Encoding -/

def encodeBlock (b : ArxBlock) : List UInt8 :=
  let p := (Arx.encode b.prog).data.toList
  Arx.u32le p.length ++ p ++ Arx.u32le b.instances.length ++
    b.instances.flatMap fun x => x.1.flatMap Arx.u32le ++ x.2.flatMap Arx.u32le

/-- `SLAX` v1 (module docs). -/
def encode (c : SlabArxCircuit) : ByteArray :=
  let s := (encodeSlabCircuitSlbc c.base).data.toList
  ⟨("SLAX".toUTF8.toList ++ Arx.u32le 1 ++ Arx.u32le s.length ++ s ++ Arx.u32le c.arx.length ++
    c.arx.flatMap encodeBlock).toArray⟩

/-! ## A small circuit: one SHA-256 compression with public outputs -/

/-- Words `0 .. 23` hold `H ++ M`, words `24 .. 31` the compression, which is the public output.
The base circuit has no rows: the block alone relates the outputs to the inputs. -/
def sha256OneBlock : SlabArxCircuit where
  base := { numWords := 32, pubIoWords := (List.range 8).map (24 + ·), andRows := [] }
  arx := [⟨32, Dsig.Curves.Sha256Arx.prog, [(List.range 24, (List.range 8).map (24 + ·))]⟩]

theorem sha256OneBlock_wf : sha256OneBlock.WF := by
  intro b hb
  simp only [sha256OneBlock, List.mem_singleton] at hb
  subst hb
  refine ⟨Or.inl rfl, Dsig.Curves.Sha256Arx.prog_wf, ?_⟩
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  refine ⟨by simp [Dsig.Curves.Sha256Arx.prog], by simp [Dsig.Curves.Sha256Arx.prog], ?_⟩
  intro i hi
  simp only [List.mem_append, List.mem_range, List.mem_map] at hi
  rcases hi with hi | ⟨j, hj, rfl⟩ <;> simp [sha256OneBlock] <;> omega

/-- A satisfying witness of `sha256OneBlock` with public words `pubIo` has
`pubIo = sha256Compress H M` (low halves) for the `H`, `M` its words `0 .. 23` carry. -/
theorem sha256OneBlock_sound (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : sha256OneBlock.Sat pubIo w) (H : Vector UInt32 8) (M : Vector UInt32 16)
    (hH : ∀ (i : Nat) (_ : i < 8), UInt32.ofBitVec ((w i).setWidth 32) = H[i])
    (hM : ∀ (j : Nat) (_ : j < 16), UInt32.ofBitVec ((w (8 + j)).setWidth 32) = M[j]) :
    ∀ (i : Nat) (hi : i < 8) (hp : i < pubIo.length),
      UInt32.ofBitVec ((pubIo[i]'hp).setWidth 32) = (sha256Compress H M)[i] := by
  intro i hi hp
  obtain ⟨⟨_, hpub, _⟩, harx⟩ := h
  have hb := harx _ (List.mem_singleton_self _)
  have hx := sha256_sound _ w hb _ (List.mem_singleton_self _) H M (by simp)
    (fun i hi => by simpa [List.getD_eq_getElem?_getD, hi, show i < 24 by omega] using hH i hi)
    (fun j hj => by simpa [List.getD_eq_getElem?_getD, show 8 + j < 24 by omega] using hM j hj) i hi
  have hw := hpub i hp (by simp [sha256OneBlock]; exact hi)
  simp only [sha256OneBlock, List.getElem_map, List.getElem_range] at hw
  rw [← hw]
  simpa [List.getD_eq_getElem?_getD, hi] using hx

end Dsig.Compiler.SlabArx
