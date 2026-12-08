import PanZk.ZkTls.ChaChaPolyEmit
import PanZk.Passkey.Sha256Slab

/-! # `PanZk.ZkTls.HkdfSha256Emit` — the SHA-256 compression as a word-spine gadget for the TLS 1.3 key schedule

`panzk-zktls` derives a record's `ChaCha20-Poly1305` key and IV inside the proof, from a hidden
TLS 1.3 handshake secret, by `HKDF-SHA256` (RFC 8446 §7.1). Every `HMAC-SHA256` there is four
compressions, and each compression is one embedding of the gadget emitted here.

* `sha256_compress.wprog` (`sha256CompressProg`, `sha256Compress_sound`): the 912 rows of
  `PanZk.Passkey.Sha256Slab.compressRows 0`, re-expressed row for row in the `WordProg` form the
  ChaCha20-Poly1305 gadgets use. The translation changes no row: `rowE_sat` is an `iff`, so the
  soundness theorem is `Sha256Slab.compressRows_sound` itself. A 32-bit value is the low half of a
  64-bit word (`Sha256Slab.u`); the input chaining value is at words `sIdx 0 0 i`, the block at
  words `0..16` and the output chaining value at words `920..928`.
* `xor3.wprog` (`xor3Prog`, `xor3_sound`): `w 0 = w 1 ^^^ w 2` on one row. With `w 2` pinned
  public it is the HMAC `ipad`/`opad` key block, the per-record nonce `write_iv ^^^ seq` and the
  ChaCha20 block counter.

What these gadgets do not state: how compressions chain, which block words are public, and how
SHA-256's big-endian output words map onto ChaCha20's little-endian key words. That wiring is
`panzk-zktls`'s `key_schedule` module. -/

namespace PanZk.ZkTls.HkdfSha256Emit

open Dsig.Compiler.SlabCircuit (SlabShiftOp SlabLin SlabAndRow)
open PanZk.ZkTls.ChaChaPolyEmit (ExtShiftOp WordLin WordAndRow WordProg encodeCsrWprg)
open PanZk.Passkey.Sha256Slab (compressRows compressRows_sound compressRows_length regionWords u
  sIdx wIdx oIdx)
open Dsig.Emit.RealCrypto (sha256Compress)

set_option autoImplicit false

/-! ## `SlabLin` rows as `WordLin` rows -/

/-- A `SlabShiftOp` as the `ExtShiftOp` with the same wire tag. -/
def opE : SlabShiftOp → ExtShiftOp
  | .id => .id
  | .sll s => .sll s
  | .srl s => .srl s
  | .sar s => .sar s
  | .rotr32 s => .rotr32 s
  | .rotr64 s => .rotr64 s
  | .sll32 s => .sll32 s
  | .srl32 s => .srl32 s

theorem opE_eval (op : SlabShiftOp) (x : BitVec 64) : (opE op).eval x = op.eval x := by
  cases op <;> rfl

def linE (l : SlabLin) : WordLin := ⟨l.constWord, l.terms.map (fun t => (t.1, opE t.2))⟩

theorem linE_eval (l : SlabLin) (w : Nat → BitVec 64) : (linE l).eval w = l.eval w := by
  simp only [linE, WordLin.eval, SlabLin.eval, List.foldl_map, opE_eval]

def rowE (r : SlabAndRow) : WordAndRow := ⟨linE r.a, linE r.b, linE r.c⟩

theorem rowE_sat (r : SlabAndRow) (w : Nat → BitVec 64) : (rowE r).Sat w ↔ r.Sat w := by
  simp only [rowE, WordAndRow.Sat, SlabAndRow.Sat, linE_eval]

/-! ## The compression gadget -/

/-- **`sha256_compress.wprog`**: 936 words, 912 rows. -/
def sha256CompressProg : WordProg := ⟨regionWords, (compressRows 0).map rowE⟩

theorem sha256CompressProg_shape :
    sha256CompressProg.wordCount = 936 ∧ sha256CompressProg.rows.length = 912 :=
  ⟨rfl, by simp only [sha256CompressProg, List.length_map, compressRows_length]⟩

theorem sha256CompressProg_sat_iff (w : Nat → BitVec 64) :
    sha256CompressProg.Sat w ↔ ∀ r ∈ compressRows 0, r.Sat w := by
  constructor
  · intro h r hr
    exact (rowE_sat r w).1 (h (rowE r) (List.mem_map.2 ⟨r, hr, rfl⟩))
  · intro h r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact (rowE_sat r w).2 (h r hr)

/-- **Soundness of `sha256_compress.wprog`.** With the chaining value `H` at the words
`sIdx 0 0 i` and the block `M` at the words `0..16`, a satisfying assignment holds
`sha256Compress H M` at the words `920..928`. -/
theorem sha256Compress_sound (w : Nat → BitVec 64) (H : Vector UInt32 8) (M : Vector UInt32 16)
    (hsat : sha256CompressProg.Sat w)
    (hH : ∀ (i : Nat) (hi : i < 8), u (w (sIdx 0 0 i)) = H[i])
    (hM : ∀ (j : Nat) (hj : j < 16), u (w (wIdx 0 j)) = M[j]) :
    ∀ (i : Nat) (hi : i < 8), u (w (oIdx 0 i)) = (sha256Compress H M)[i] :=
  compressRows_sound 0 w H M ((sha256CompressProg_sat_iff w).1 hsat) hH hM

/-- Where `panzk-zktls` wires the chaining value in: `a..d` at words `211, 210, 209, 208` and
`e..h` at words `279, 278, 277, 276`. -/
theorem sha256Compress_input_words :
    (List.range 8).map (sIdx 0 0) = [211, 210, 209, 208, 279, 278, 277, 276] := by decide

/-- The block is words `0..16` and the output chaining value is words `920..928`. -/
theorem sha256Compress_io_words :
    (List.range 16).map (wIdx 0) = List.range 16 ∧
      (List.range 8).map (oIdx 0) = [920, 921, 922, 923, 924, 925, 926, 927] := by decide

/-! ## The three-word XOR gadget -/

/-- **`xor3.wprog`**: 3 words, 1 row, `w 0 ^^^ w 1 ^^^ w 2 = 0`. -/
def xor3Prog : WordProg :=
  ⟨3, [WordAndRow.linearZero (((WordLin.word 0).xorC (WordLin.word 1)).xorC (WordLin.word 2))]⟩

theorem xor3Prog_shape : xor3Prog.wordCount = 3 ∧ xor3Prog.rows.length = 1 := ⟨rfl, rfl⟩

theorem xor3Prog_wf : xor3Prog.wfB = true := by decide

/-- **Soundness of `xor3.wprog`.** -/
theorem xor3_sound (w : Nat → BitVec 64) (hsat : xor3Prog.Sat w) : w 0 = w 1 ^^^ w 2 := by
  have h := hsat _ (List.mem_singleton.2 rfl)
  rw [WordAndRow.sat_linearZero_iff, WordLin.eval_xorC, WordLin.eval_xorC, WordLin.eval_word,
    WordLin.eval_word, WordLin.eval_word] at h
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hi := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi ⊢
  cases h0 : (w 0).getLsbD i <;> cases h1 : (w 1).getLsbD i <;> cases h2 : (w 2).getLsbD i <;>
    simp [h0, h1, h2] at hi ⊢

/-- A flipped bit is refused: the row is an equation, not an inequality. -/
theorem tooth_xor3_rejects_flipped_bit :
    ¬ xor3Prog.Sat (fun i => if i = 0 then 1#64 else 0#64) := by
  intro hsat
  have h := xor3_sound _ hsat
  exact absurd h (by decide)

/-! ## Emission -/

def allHkdfArtifacts : List (String × WordProg) :=
  [("sha256_compress.wprog", sha256CompressProg), ("xor3.wprog", xor3Prog)]

/-- Emit both gadgets into the directory named by the sole argument. A gadget that names a word
outside its own word count is not written. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [outDir] =>
    let dir : System.FilePath := outDir
    IO.FS.createDirAll dir
    for (fname, prog) in allHkdfArtifacts do
      if !prog.wfB then
        IO.eprintln s!"{fname}: a row names a word outside the program"
        return 1
      let bytes := encodeCsrWprg prog
      let path := dir / fname
      IO.FS.writeBinFile path bytes
      IO.println s!"WPRG {path} (words={prog.wordCount}, rows={prog.rows.length}, bytes={bytes.size})"
    return 0
  | _ =>
    IO.eprintln "usage: lean --run HkdfSha256Emit.lean OUT_DIR"
    return 2

end PanZk.ZkTls.HkdfSha256Emit

/--
info: 'PanZk.ZkTls.HkdfSha256Emit.sha256Compress_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.ZkTls.HkdfSha256Emit.sha256Compress_sound

/--
info: 'PanZk.ZkTls.HkdfSha256Emit.xor3_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.ZkTls.HkdfSha256Emit.xor3_sound
