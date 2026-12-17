import PanZk.Solana.Blake3Slab
import PanZk.Passkey.Sha256Chain
import Dsig.Curves.Ed25519

/-!
# `N` independent hash compressions as one `SlabCircuit`, for measuring what a compression costs

Each circuit holds `N` copies of the rows a consumer proves one compression with, every copy
reading its own input words, so a circuit of `2N` compressions differs from one of `N` by exactly
`N` compressions and `t(2N) - t(N)` is their marginal prover cost
(`panzk-zkvm/tests/hash_cost.rs`; `lake exe panzk-hash-cost-emit DIR` writes the circuits).

* `blake3Bench N`: `Blake3Slab.compressRows`, 800 rows over 800 fresh words, the rows of the
  Solana lattice hash (`LatticeSlab`). Compression `k` reads its 28 input words (chaining value,
  block, counter low and high, block length, flags) at `b3Base k`; the four IV words are shared
  by all compressions and pinned by four rows. `blake3Bench_sound`.
* `sha256Bench N`: `Sha256Slab.compressRows`, 912 rows in a 936-word region, the rows of the
  WebAuthn, zkTLS and Solana bank hashes (`Sha256Chain`). The 24 input words are inside the
  region. `sha256Bench_sound`.
* `sha512Bench N`: `WordProg.compile` of `Sha512.compressProg`, 2208 rows over 2208 fresh words,
  the compression of the Ed25519 circuit (`Ed25519.shaChain`), after its 24 input words.
  `sha512Bench_sound`.

The public words are compression 0's output words, so the statement has the same size for
every `N`.
-/

namespace PanZk.HashCost

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey.Sha256Slab (u u_ofNat wd sIdx oIdx wIdx)
open Dsig.Emit.RealCrypto (sha256Compress)
open Dsig.Curves PanZk.Solana PanZk.Passkey

set_option autoImplicit false

/-! ## BLAKE3 -/

/-- Words of one BLAKE3 compression: 28 input words, then the 800 words `compressRows` writes. -/
def b3Stride : Nat := 28 + Blake3Slab.freshWords

/-- First word of compression `k`; words `0 .. 3` hold the IV words all compressions read. -/
def b3Base (k : Nat) : Nat := 4 + b3Stride * k

/-- Compression `k` reads its chaining value at `b3Base k`, its block at `+ 8`, its counter low
and high words, block length and flags at `+ 24`, and the IV words at `0 .. 3`. -/
def b3Inputs (k : Nat) : Blake3Slab.Inputs :=
  ⟨fun i => b3Base k + i.val, fun i => b3Base k + 8 + i.val, fun i => b3Base k + 24 + i.val, fun i => i.val⟩

/-- Output word `i < 16` of compression `k`. -/
def b3Out (k i : Nat) : Nat := b3Base k + 28 + 784 + i

/-- Word `j` of the BLAKE3 IV. -/
def ivWord (j : Nat) : UInt32 := if h : j < 8 then PanZk.Solana.Blake3.iv[j] else 0

/-- Words `0 .. 3` hold the first four IV words. -/
def ivRows : List SlabAndRow :=
  (List.range 4).map fun j => SlabAndRow.eqLin (wd j) (SlabLin.const (BitVec.ofNat 64 (ivWord j).toNat))

def blake3Bench (N : Nat) : SlabCircuit :=
  { numWords := 4 + b3Stride * N
    pubIoWords := (List.range 8).map (b3Out 0)
    andRows := ivRows ++ (List.range N).flatMap fun k => Blake3Slab.compressRows (b3Inputs k) (b3Base k + 28) }

/-- The free input words: 28 per compression. -/
def blake3BenchInputs (N : Nat) : List Nat :=
  (List.range N).flatMap fun k => (List.range 28).map (b3Base k + ·)

theorem ofNat_lo (a b : UInt32) : UInt32.ofNat (a.toNat + 2 ^ 32 * b.toNat) = a := by
  apply UInt32.toNat_inj.1
  rw [UInt32.toNat_ofNat']
  have := a.toNat_lt
  omega

theorem ofNat_hi (a b : UInt32) : UInt32.ofNat ((a.toNat + 2 ^ 32 * b.toNat) / 2 ^ 32) = b := by
  apply UInt32.toNat_inj.1
  rw [UInt32.toNat_ofNat']
  have := a.toNat_lt
  have := b.toNat_lt
  omega

/-- **Every BLAKE3 compression of the bench computes `Blake3.compress`.** On a trace satisfying
the rows, output word `i` of compression `k` is word `i` of the compression of the chaining value,
block, counter (low word plus `2^32` times the high word), block length and flags in its input
words. -/
theorem blake3Bench_sound (N : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ (blake3Bench N).andRows, r.Sat w)
    (k : Nat) (hk : k < N) (i : Fin 16) :
    u (w (b3Out k i.val)) =
      (PanZk.Solana.Blake3.compress (Vector.ofFn fun j : Fin 8 => u (w (b3Base k + j.val)))
        (Vector.ofFn fun j : Fin 16 => u (w (b3Base k + 8 + j.val)))
        ((u (w (b3Base k + 24))).toNat + 2 ^ 32 * (u (w (b3Base k + 25))).toNat)
        (u (w (b3Base k + 26))) (u (w (b3Base k + 27))))[i] := by
  have hc : ∀ r ∈ Blake3Slab.compressRows (b3Inputs k) (b3Base k + 28), r.Sat w := fun r hr =>
    h r (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hr⟩))
  have hiv : ∀ j : Fin 4, u (w ((b3Inputs k).iv j)) = PanZk.Solana.Blake3.iv[j] := by
    intro ⟨j, hj⟩
    have hr := (eqLin_sat_iff w _ _).1
      (h (SlabAndRow.eqLin (wd j) (SlabLin.const (BitVec.ofNat 64 (ivWord j).toNat)))
        (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
    rw [eval_word, eval_const] at hr
    show u (w j) = _
    rw [hr, u_ofNat, UInt32.ofNat_toNat]
    simp only [ivWord, show j < 8 by omega, ↓reduceDIte, Fin.getElem_fin]
  exact Blake3Slab.compressRows_sound (b3Inputs k) (b3Base k + 28) w
    (Vector.ofFn fun j : Fin 8 => u (w (b3Base k + j.val)))
    (Vector.ofFn fun j : Fin 16 => u (w (b3Base k + 8 + j.val)))
    ((u (w (b3Base k + 24))).toNat + 2 ^ 32 * (u (w (b3Base k + 25))).toNat)
    (u (w (b3Base k + 26))) (u (w (b3Base k + 27))) hc
    (fun j => by simp [b3Inputs]) (fun j => by simp [b3Inputs]) hiv
    (ofNat_lo _ _).symm (ofNat_hi _ _).symm rfl rfl i

/-! ## SHA-256 -/

/-- First word of compression `k`'s 936-word region. -/
def s2Base (k : Nat) : Nat := Sha256Slab.regionWords * k

def sha256Bench (N : Nat) : SlabCircuit :=
  { numWords := Sha256Slab.regionWords * N
    pubIoWords := (List.range 8).map (oIdx (s2Base 0))
    andRows := (List.range N).flatMap fun k => Sha256Slab.compressRows (s2Base k) }

/-- The free input words: each region's block and input chaining value. -/
def sha256BenchInputs (N : Nat) : List Nat :=
  (List.range N).flatMap fun k => (List.range 16).map (wIdx (s2Base k)) ++ (List.range 8).map (sIdx (s2Base k) 0)

/-- **Every SHA-256 compression of the bench computes `sha256Compress`** of the input chaining
value and block words of its region. -/
theorem sha256Bench_sound (N : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ (sha256Bench N).andRows, r.Sat w)
    (k : Nat) (hk : k < N) (i : Nat) (hi : i < 8) :
    u (w (oIdx (s2Base k) i)) =
      (sha256Compress (Vector.ofFn fun j : Fin 8 => u (w (sIdx (s2Base k) 0 j.val)))
        (Vector.ofFn fun j : Fin 16 => u (w (wIdx (s2Base k) j.val))))[i] :=
  Sha256Slab.compressRows_sound (s2Base k) w _ _
    (fun r hr => h r (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hr⟩))
    (fun j hj => by rw [Vector.getElem_ofFn]) (fun j hj => by rw [Vector.getElem_ofFn]) i hi

/-! ## SHA-512 -/

/-- Words of one SHA-512 compression: 24 input words, then the 2208 words of the compiled
program (`sha512Fresh`). -/
def s5Stride : Nat := 2232

def s5Base (k : Nat) : Nat := s5Stride * k

/-- Registers `0 .. 23` of `compressProg` for compression `k`: the chaining value, then the block. -/
def s5Regs (k : Nat) : List Nat := (List.range 8).map (s5Base k + ·) ++ (List.range 16).map (s5Base k + 8 + ·)

def s5Compiled (k : Nat) : Piece × List Nat × Nat :=
  WordProg.compile (s5Regs k) (s5Base k + 24) Dsig.Curves.Sha512.compressProg

/-- Output word `i < 8` of compression `k`. -/
def s5Out (k i : Nat) : Nat := (s5Compiled k).2.1.getD (1464 + i) 0

-- The compiled program writes 2208 words after its inputs.
#guard (s5Compiled 0).2.2 == s5Stride

def sha512Bench (N : Nat) : SlabCircuit :=
  { numWords := s5Stride * N
    pubIoWords := (List.range 8).map (s5Out 0)
    andRows := (List.range N).flatMap fun k => (s5Compiled k).1.ands }

def sha512BenchInputs (N : Nat) : List Nat := (List.range N).flatMap s5Regs

theorem compile_muls : ∀ (ops : List WordProg.WOp) (regs : List Nat) (base : Nat),
    (WordProg.compile regs base ops).1.muls = []
  | [], _, _ => rfl
  | op :: ops, regs, base => by
    show (WordProg.opPiece regs base op).muls ++
      (WordProg.compile (regs ++ [WordProg.opOut base op]) (base + WordProg.opWords op) ops).1.muls = []
    rw [compile_muls ops]
    cases op <;> rfl

/-- **Every SHA-512 compression of the bench computes `Sha512.compress`** of its eight chaining
words and sixteen block words. -/
theorem sha512Bench_sound (N : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ (sha512Bench N).andRows, r.Sat w)
    (k : Nat) (hk : k < N) :
    (List.range 8).map (fun i => w (s5Out k i)) =
      Dsig.Curves.Sha512.compress ((List.range 8).map fun i => w (s5Base k + i))
        ((List.range 16).map fun j => w (s5Base k + 8 + j)) := by
  have hsat : (s5Compiled k).1.Sat w :=
    ⟨fun r hr => h r (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hr⟩),
     by rw [s5Compiled, compile_muls]; simp⟩
  have hw := WordProg.compile_sound w Dsig.Curves.Sha512.compressProg (s5Regs k) ((s5Regs k).map w)
    (s5Base k + 24) (Dsig.Curves.Ed25519.holds_map w _)
    (by simpa [s5Regs] using Dsig.Curves.Sha512.compressProg_wf) hsat
  have hev := Dsig.Curves.Sha512.compressProg_eval ((List.range 8).map fun i => w (s5Base k + i))
    ((List.range 16).map fun j => w (s5Base k + 8 + j)) (by simp) (by simp)
  have hlen := WordProg.compile_regs_length Dsig.Curves.Sha512.compressProg (s5Regs k) (s5Base k + 24)
  have hmap : (s5Regs k).map w =
      (List.range 8).map (fun i => w (s5Base k + i)) ++ (List.range 16).map (fun j => w (s5Base k + 8 + j)) := by
    simp [s5Regs, Function.comp_def]
  rw [hmap] at hw
  apply List.ext_getElem (by simp [Dsig.Curves.Ed25519.compress_length])
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  have hreg := hw.2 (1464 + i) (by
    rw [hlen]; simp [s5Regs, Dsig.Curves.Ed25519.compressProg_length]; omega)
  simp only [List.getElem_map, List.getElem_range]
  rw [s5Out, s5Compiled, hreg, hev i hi]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Dsig.Curves.Ed25519.compress_length]; exact hi),
    Option.getD_some]

end PanZk.HashCost
