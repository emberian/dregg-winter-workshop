import Dsig.Curves.Verify
import Dsig.Curves.Sha512
import Dsig.Curves.ModL
import Dsig.Curves.Strict

/-!
# `Dsig.Curves.Ed25519` — Ed25519 verification (RFC 8032 section 5.1.7) as one circuit

`ed25519Circuit n` checks a signature `(R, S)` on a message under a key `A`, given the message
hashed as `n` padded SHA-512 blocks of the bytes `R || A || M`:

* words 0..3 `S`, 8..11 the encoding of `A`, 12..15 the encoding of `R` and the `16 n` block
  words from `verifyWords` on are public (block words big-endian, as SHA-512 reads them);
* the first eight block words are the byte-swapped encodings of `R` and `A` (`bswap`);
* the blocks are hashed from the SHA-512 initial value (`Sha512.compress`, `hashBlocks`);
* `k` (words 4..7) is the digest read as a little-endian integer, reduced modulo `L`
  (`ModL.modL`, `k < L`);
* `Verify.verifyPiece` holds: the encodings decode, `S < L`, `[S] B + [k] (-A) = R`;
* and neither `A` nor `R` has small order (`Strict.strictPoint`), as `verify_strict` requires.

`ed25519Circuit_sound` states all of this about every satisfying trace.

Not checked here: the padding of the last block (the caller supplies padded blocks; `Accepts`
fixes them from the message bytes).
-/

namespace Dsig.Curves.Ed25519

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Curves
open Dsig.Curves.Fp25519 Dsig.Curves.FpOps Dsig.Curves.FieldProg Dsig.Curves.Edwards Dsig.Curves.Ladder
open Dsig.Curves.Verify

set_option autoImplicit false

/-! ## Byte swap -/

def m16 : BitVec 64 := 0x0000FFFF0000FFFF#64
def m16' : BitVec 64 := 0xFFFF0000FFFF0000#64
def m8 : BitVec 64 := 0x00FF00FF00FF00FF#64
def m8' : BitVec 64 := 0xFF00FF00FF00FF00#64

/-- Reverse the eight bytes of a word: swap the halves, then the 16-bit pairs, then the bytes. -/
def bswap (x : BitVec 64) : BitVec 64 :=
  let r := x.rotateRight 32
  let s := ((r &&& m16) <<< 16) ^^^ ((r &&& m16') >>> 16)
  ((s &&& m8) <<< 8) ^^^ ((s &&& m8') >>> 8)

#guard bswap 0x0102030405060708#64 == 0x0807060504030201#64
#guard bswap 0x00000000000000FF#64 == 0xFF00000000000000#64

def rot32 (i : Nat) : SlabLin := SlabLin.shift i (.rotr64 32)

/-- `bswap (w x)` as a linear form over the four words `g .. g + 3`. -/
def bswapLin (g : Nat) : SlabLin :=
  (SlabLin.shift (g + 2) (.sll 8)).xor (SlabLin.shift (g + 3) (.srl 8))

def s16Lin (g : Nat) : SlabLin := (SlabLin.shift g (.sll 16)).xor (SlabLin.shift (g + 1) (.srl 16))

/-- Four AND rows for `bswap (w x)`, words `g .. g + 3`. -/
def bswapPiece (x g : Nat) : Piece :=
  ⟨[⟨rot32 x, SlabLin.const m16, SlabLin.word g⟩, ⟨rot32 x, SlabLin.const m16', SlabLin.word (g + 1)⟩,
    ⟨s16Lin g, SlabLin.const m8, SlabLin.word (g + 2)⟩, ⟨s16Lin g, SlabLin.const m8', SlabLin.word (g + 3)⟩], [],
   [(g, .andXor (rot32 x) (SlabLin.const m16) SlabLin.zero),
    (g + 1, .andXor (rot32 x) (SlabLin.const m16') SlabLin.zero),
    (g + 2, .andXor (s16Lin g) (SlabLin.const m8) SlabLin.zero),
    (g + 3, .andXor (s16Lin g) (SlabLin.const m8') SlabLin.zero)]⟩

theorem andRow_eq {w : Nat → BitVec 64} {a b : SlabLin} {c : Nat} (h : (⟨a, b, SlabLin.word c⟩ : SlabAndRow).Sat w) :
    w c = a.eval w &&& b.eval w := by
  have := BitVec.xor_eq_zero_iff.1 h
  rw [eval_word] at this; exact this.symm

theorem bswapPiece_sound {w : Nat → BitVec 64} {x g : Nat} (h : (bswapPiece x g).Sat w) :
    (bswapLin g).eval w = bswap (w x) := by
  have r0 := andRow_eq (w := w) (a := rot32 x) (b := SlabLin.const m16) (c := g) (h.1 _ (by simp [bswapPiece]))
  have r1 := andRow_eq (w := w) (a := rot32 x) (b := SlabLin.const m16') (c := g + 1) (h.1 _ (by simp [bswapPiece]))
  have r2 := andRow_eq (w := w) (a := s16Lin g) (b := SlabLin.const m8) (c := g + 2) (h.1 _ (by simp [bswapPiece]))
  have r3 := andRow_eq (w := w) (a := s16Lin g) (b := SlabLin.const m8') (c := g + 3) (h.1 _ (by simp [bswapPiece]))
  have hrot : (rot32 x).eval w = (w x).rotateRight 32 := by
    simp [rot32, Dsig.Compiler.SlabGadgets.eval_shift, SlabShiftOp.eval]
  have h16 : (s16Lin g).eval w = (w g <<< 16) ^^^ (w (g + 1) >>> 16) := by
    simp only [s16Lin, eval_xor, Dsig.Compiler.SlabGadgets.eval_shift]
    rw [eval_sll _ _ (by decide), eval_srl _ _ (by decide)]; rfl
  rw [hrot, eval_const] at r0 r1
  rw [h16, eval_const] at r2 r3
  simp only [bswapLin, eval_xor, Dsig.Compiler.SlabGadgets.eval_shift]
  rw [eval_sll _ _ (by decide), eval_srl _ _ (by decide)]
  simp only [bswap]
  rw [r2, r3, r0, r1]
  rfl

/-! ## Hashing the blocks -/

/-- SHA-512 of padded blocks: the compressions from the initial value. -/
def hashBlocks (blocks : List (List (BitVec 64))) : List (BitVec 64) := blocks.foldl Sha512.compress Sha512.IV

/-- The digest read as a little-endian 512-bit integer. -/
def digestLE (H : List (BitVec 64)) : Nat := limbVal (fun _ => 0#64) (H.map fun x => SlabLin.const (bswap x))

theorem holds_map (w : Nat → BitVec 64) (regs : List Nat) : WordProg.Holds w regs (regs.map w) := by
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some]

section Chain

variable (prog : List WordProg.WOp) (B0 S0 : Nat) (iv : List Nat)

def blockRegs (j : Nat) : List Nat := (List.range 16).map fun t => B0 + 16 * j + t

def shaChain : Nat → Piece × List Nat × Nat
  | 0 => (Piece.empty, iv, S0)
  | j + 1 =>
    let r := shaChain j
    let c := WordProg.compile (r.2.1 ++ blockRegs B0 j) r.2.2 prog
    (r.1 ++ c.1, (List.range 8).map (fun i => c.2.1.getD (1464 + i) 0), c.2.2)

theorem shaChain_succ (j : Nat) : shaChain prog B0 S0 iv (j + 1) =
    ((shaChain prog B0 S0 iv j).1 ++
        (WordProg.compile ((shaChain prog B0 S0 iv j).2.1 ++ blockRegs B0 j) (shaChain prog B0 S0 iv j).2.2 prog).1,
      (List.range 8).map (fun i =>
        (WordProg.compile ((shaChain prog B0 S0 iv j).2.1 ++ blockRegs B0 j) (shaChain prog B0 S0 iv j).2.2
          prog).2.1.getD (1464 + i) 0),
      (WordProg.compile ((shaChain prog B0 S0 iv j).2.1 ++ blockRegs B0 j) (shaChain prog B0 S0 iv j).2.2
        prog).2.2) := by
  rw [shaChain]

theorem compress_length (H M : List (BitVec 64)) : (Sha512.compress H M).length = 8 := by
  simp [Sha512.compress]

theorem foldl_compress_length (bs : List (List (BitVec 64))) (H : List (BitVec 64)) (hH : H.length = 8) :
    (bs.foldl Sha512.compress H).length = 8 := by
  induction bs generalizing H with
  | nil => exact hH
  | cons b bs ihb => exact ihb _ (compress_length _ _)

theorem compressProg_length : Sha512.compressProg.length = 1448 := by
  simp [Sha512.compressProg, (Sha512.schedOps_wf 64).2, (Sha512.roundOps_wf 80 (Nat.le_refl _)).2,
    Sha512.finalOps]

theorem shaChain_sound (w : Nat → BitVec 64) (hiv : iv.map w = Sha512.IV) (hivl : iv.length = 8) :
    ∀ j, (shaChain Sha512.compressProg B0 S0 iv j).1.Sat w →
      (shaChain Sha512.compressProg B0 S0 iv j).2.1.length = 8 ∧
      (shaChain Sha512.compressProg B0 S0 iv j).2.1.map w = hashBlocks ((List.range j).map fun j' => (blockRegs B0 j').map w)
  | 0, _ => by
    refine ⟨hivl, ?_⟩
    show iv.map w = Sha512.IV
    exact hiv
  | j + 1, h => by
    rw [shaChain_succ] at h ⊢
    obtain ⟨h1, h2⟩ := Piece.sat_append.1 h
    obtain ⟨hl8, ih⟩ := shaChain_sound w hiv hivl j h1
    generalize shaChain Sha512.compressProg B0 S0 iv j = r at ih h2 hl8 ⊢
    have hw := WordProg.compile_sound w Sha512.compressProg (r.2.1 ++ blockRegs B0 j)
      ((r.2.1 ++ blockRegs B0 j).map w) r.2.2 (holds_map w _)
      (by simpa [blockRegs, hl8] using Sha512.compressProg_wf) h2
    have hev := Sha512.compressProg_eval (r.2.1.map w) ((blockRegs B0 j).map w) (by simp [hl8]) (by simp [blockRegs])
    have hlen := WordProg.compile_regs_length Sha512.compressProg (r.2.1 ++ blockRegs B0 j) r.2.2
    rw [List.map_append] at hw
    refine ⟨by simp, ?_⟩
    have hrhs : hashBlocks ((List.range (j + 1)).map fun j' => (blockRegs B0 j').map w) =
        Sha512.compress (r.2.1.map w) ((blockRegs B0 j).map w) := by
      rw [List.range_succ, List.map_append, hashBlocks, List.foldl_append, ← hashBlocks, ← ih]
      rfl
    rw [hrhs]
    apply List.ext_getElem (by simp [compress_length])
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    have hreg := hw.2 (1464 + i) (by rw [hlen]; simp [hl8, blockRegs, compressProg_length]; omega)
    have e := hev i hi
    simp only [List.getElem_map, List.getElem_range]
    rw [hreg, e]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [compress_length]; exact hi), Option.getD_some]

end Chain

/-! ## The circuit -/

/-- Words `base, base + 1, …` pinned to the constants `cs`. -/
def constWords : List (BitVec 64) → Nat → Piece
  | [], _ => Piece.empty
  | c :: cs, base =>
    let r := constWords cs (base + 1)
    ⟨SlabAndRow.eqLin (SlabLin.word base) (SlabLin.const c) :: r.ands, r.muls, (base, .lin (SlabLin.const c)) :: r.steps⟩

theorem constWords_sound (w : Nat → BitVec 64) : ∀ (cs : List (BitVec 64)) (base : Nat),
    (constWords cs base).Sat w → ((List.range cs.length).map fun i => base + i).map w = cs
  | [], _, _ => rfl
  | c :: cs, base, h => by
    have hrow := (eqLin_sat_iff w _ _).1 (h.1 _ (List.mem_cons_self ..))
    have ih := constWords_sound w cs (base + 1) ⟨fun r hr => h.1 r (List.mem_cons_of_mem _ hr), h.2⟩
    rw [eval_word, eval_const] at hrow
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, hrow]
    congr 1
    refine Eq.trans ?_ ih
    simp only [List.map_map]
    apply List.map_congr_left
    intro i _
    simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 i]

/-- Hint 3: `q` (outputs 0..4) and `k` (outputs 5..8) of the division of the eight words by `L`.
Hint 4: block word `k` of the caller's padded messages. -/
def divHint : Nat := 3
def blockHint : Nat := 4

/-- `x` byte-swapped equals word `t`: gadget words `g .. g + 3`. -/
def bswapTo (x g t : Nat) : Piece :=
  bswapPiece x g ++ ⟨[SlabAndRow.eqLin (SlabLin.word t) (bswapLin g)], [], []⟩

/-! ## Hashing `R ‖ A ‖ M` and reducing modulo `L`, at any word layout

`HashLayout.piece n` hashes `n` blocks whose first eight words are the byte-swapped encodings of
`R` and `A`, and reduces the digest modulo `L` into the four words of `k`. The Ed25519 circuit
uses it at `layout n`; `Dsig.Curves.HashCircuit` places one per signature. -/

/-- Where the hashing words are. -/
structure HashLayout where
  /-- The four words of the encoding of `A`. -/
  a : Nat
  /-- The four words of the encoding of `R`. -/
  r : Nat
  /-- The four words of `k`. -/
  k : Nat
  /-- The first of the `16 n` block words. -/
  b : Nat
  /-- The first scratch word. -/
  g : Nat
  /-- The index of the first block word among the caller's block words (`blockHint`). -/
  off : Nat

namespace HashLayout

variable (L : HashLayout) (n : Nat)

def I0 : Nat := L.g + 32
def S0 : Nat := L.I0 + 8
def ivWords : List Nat := (List.range 8).map fun i => L.I0 + i

def chain : Piece × List Nat × Nat := shaChain Sha512.compressProg L.b L.S0 L.ivWords n

def D0 : Nat := (L.chain n).2.2
def hWords : List Nat := (List.range 8).map fun i => L.D0 n + 5 * i + 4
def qWords : List Nat := (List.range 5).map fun i => L.D0 n + 40 + i
def kWords : List Nat := [L.k, L.k + 1, L.k + 2, L.k + 3]
/-- The first word after the hashing. -/
def hashEnd : Nat := L.D0 n + 109

/-- The block words are inputs: only witness steps. -/
def blockIn : Piece :=
  ⟨[], [], (List.range (16 * n)).map fun j => (L.b + j, WitOp.hint blockHint [] (L.off + j))⟩

/-- The first eight block words are `bswap` of the encodings of `R` and `A`. -/
def raPiece : Piece :=
  (List.range 4).foldr (fun t acc => bswapTo (L.r + t) (L.g + 4 * t) (L.b + t) ++ acc) Piece.empty ++
    (List.range 4).foldr (fun t acc => bswapTo (L.a + t) (L.g + 16 + 4 * t) (L.b + 4 + t) ++ acc) Piece.empty

/-- Digest word `i` byte-swapped into word `D0 + 5 i + 4`. -/
def digestPiece : Piece :=
  (List.range 8).foldr (fun i acc =>
    bswapTo ((L.chain n).2.1.getD i 0) (L.D0 n + 5 * i) (L.D0 n + 5 * i + 4) ++
      ⟨[], [], [(L.D0 n + 5 * i + 4, .lin (bswapLin (L.D0 n + 5 * i)))]⟩ ++ acc) Piece.empty

def divSteps : Piece :=
  ⟨[], [], (List.range 5).map (fun i => (L.D0 n + 40 + i, WitOp.hint divHint (wordsLin (L.hWords n)) i)) ++
    (List.range 4).map (fun i => (L.k + i, WitOp.hint divHint (wordsLin (L.hWords n)) (5 + i)))⟩

def piece : Piece :=
  L.blockIn n ++ L.raPiece ++ constWords Sha512.IV L.I0 ++ (L.chain n).1 ++ L.digestPiece n ++ L.divSteps n ++
    ModL.modL (L.hWords n) (L.qWords n) L.kWords (L.D0 n + 45) ++
    (ltPiece L.kWords ModL.ellNat (L.D0 n + 105)).1

end HashLayout

section Circuit

variable (n : Nat)

def B0 : Nat := verifyWords
def G0 : Nat := B0 + 16 * n
def kWords : List Nat := [4, 5, 6, 7]

/-- The Ed25519 circuit's hashing words: `A` 8..11, `R` 12..15, `k` 4..7, the blocks from
`verifyWords`, scratch after them. -/
def layout : HashLayout := ⟨8, 12, 4, B0, G0 n, 0⟩

/-- `A`, then `R`, not of small order: words from the end of the hashing. -/
def strictA : Piece := Strict.strictPoint xAw yAw ((layout n).hashEnd n)
def strictR : Piece := Strict.strictPoint xRw yRw (Strict.strictEnd xAw yAw ((layout n).hashEnd n))

def ed25519Words : Nat := Strict.strictEnd xRw yRw (Strict.strictEnd xAw yAw ((layout n).hashEnd n))

/-- Public words: `S` (0..3), the encodings of `A` and `R` (8..15), the `16 n` block words. -/
def pubWords : List Nat := [0, 1, 2, 3] ++ (List.range 8).map (· + 8) ++ (List.range (16 * n)).map (B0 + ·)

/-- **The Ed25519 verification circuit** for a message hashed as `n` SHA-512 blocks. -/
def ed25519Circuit : Circuits.CurveCircuit :=
  Circuits.ofPiece (ed25519Words n) (pubWords n) ((layout n).piece n ++ verifyPiece ++ strictA n ++ strictR n)

def ed25519Recipe : ByteArray :=
  Circuits.encodeRecipe (ed25519Words n) 16 ((layout n).piece n ++ verifyPiece ++ strictA n ++ strictR n).steps

end Circuit

/-! ## Soundness -/

theorem bswapTo_sound {w : Nat → BitVec 64} {x g t : Nat} (h : (bswapTo x g t).Sat w) : w t = bswap (w x) := by
  obtain ⟨h1, h2⟩ := Piece.sat_append.1 h
  have := (eqLin_sat_iff w _ _).1 (h2.1 _ (List.mem_singleton_self _))
  rw [eval_word] at this
  rw [this, bswapPiece_sound h1]

theorem digestLE_cons (x : BitVec 64) (H : List (BitVec 64)) :
    digestLE (x :: H) = (bswap x).toNat + 2 ^ 64 * digestLE H := rfl

theorem limbVal_digest (w : Nat → BitVec 64) : ∀ (ws : List Nat) (H : List (BitVec 64)), ws.length = H.length →
    (∀ i, i < ws.length → w (ws.getD i 0) = bswap (H.getD i 0)) → limbVal w (wordsLin ws) = digestLE H
  | [], [], _, _ => rfl
  | x :: ws, y :: H, hl, h => by
    have h0 := h 0 (by simp)
    have ih := limbVal_digest w ws H (by simpa using hl) (fun i hi => by
      have := h (i + 1) (by simpa using hi)
      simpa using this)
    simp only [List.getD_cons_zero] at h0
    simp only [wordsLin, List.map_cons, limbVal_cons, eval_word, digestLE_cons, h0]
    rw [← ih]; rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- **Soundness of the hashing, at any layout.** On every trace satisfying `L.piece n`, with
`blocks` the `n` sixteen-word blocks from `L.b`: the first eight block words are the
byte-swapped words of the encodings of `R` and `A`, and `k` is `SHA-512` of the blocks, read
little-endian, modulo `L`. -/
theorem HashLayout.piece_sound (L : HashLayout) (n : Nat) {w : Nat → BitVec 64} (h : (L.piece n).Sat w) :
    (∀ t, t < 4 → w (L.b + t) = bswap (w (L.r + t)) ∧ w (L.b + 4 + t) = bswap (w (L.a + t))) ∧
      limbVal w (wordsLin L.kWords) =
        digestLE (hashBlocks ((List.range n).map fun j => (blockRegs L.b j).map w)) % ModL.ellNat := by
  simp only [HashLayout.piece, Piece.sat_append] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hra⟩, hiv⟩, hch⟩, hdg⟩, _⟩, hml⟩, hlt⟩ := h
  obtain ⟨hraR, hraA⟩ := Piece.sat_append.1 hra
  refine ⟨fun t ht => ⟨bswapTo_sound (foldr_sat _ w _ hraR t (List.mem_range.2 ht)),
    bswapTo_sound (foldr_sat _ w _ hraA t (List.mem_range.2 ht))⟩, ?_⟩
  have hIV : L.ivWords.map w = Sha512.IV := constWords_sound w Sha512.IV L.I0 hiv
  obtain ⟨hl8, hH⟩ := shaChain_sound L.b L.S0 L.ivWords w hIV (by simp [HashLayout.ivWords]) n hch
  have hd : ∀ i, i < 8 → w (L.D0 n + 5 * i + 4) = bswap (w ((L.chain n).2.1.getD i 0)) := by
    intro i hi
    have := foldr_sat _ w _ hdg i (List.mem_range.2 hi)
    exact bswapTo_sound (Piece.sat_append.1 this).1
  have hhv : limbVal w (wordsLin (L.hWords n)) =
      digestLE (hashBlocks ((List.range n).map fun j => (blockRegs L.b j).map w)) := by
    rw [← hH]
    apply limbVal_digest w (L.hWords n) ((L.chain n).2.1.map w) (by simp [HashLayout.hWords, HashLayout.chain, hl8])
    intro i hi
    have hi8 : i < 8 := by simpa [HashLayout.hWords] using hi
    have e1 : (L.hWords n).getD i 0 = L.D0 n + 5 * i + 4 := by
      simp [HashLayout.hWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi8]
    have e2 : ((L.chain n).2.1.map w).getD i 0 = w ((L.chain n).2.1.getD i 0) := by
      have hlt : i < (L.chain n).2.1.length := by simp only [HashLayout.chain]; rw [hl8]; exact hi8
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
    rw [e1, e2, hd i hi8]
  have hmod := ModL.modL_sound w (h := L.hWords n) (q := L.qWords n) (k := L.kWords) (base := L.D0 n + 45)
    (by simp [HashLayout.hWords]) (by simp [HashLayout.qWords]) rfl hml
  have hk := ltPiece_sound (x := L.kWords) (c := ModL.ellNat) (base := L.D0 n + 105) rfl (by decide)
    (by decide) hlt
  rw [← hhv, hmod, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk]

/-- What `Verify.verifyPiece` establishes (see `Verify.verifyPiece_sound`). -/
def VerifyStatement (w : Nat → BitVec 64) : Prop :=
  let enc := fun i => limbVal w (wordsLin [i, i + 1, i + 2, i + 3])
  let Q := ladder identity Bpt (negAff (fe w xAw) (fe w yAw)) (edAdd Bpt (negAff (fe w xAw) (fe w yAw)))
    identity (bitPairs w scalarBits)
  DecodesTo (enc 8) (limbVal w (wordsLin xAw)) (limbVal w (wordsLin yAw)) ∧
    DecodesTo (enc 12) (limbVal w (wordsLin xRw)) (limbVal w (wordsLin yRw)) ∧
    enc 0 < Verify.ellNat ∧ Q.X - fe w xRw * Q.Z = 0 ∧ Q.Y - fe w yRw * Q.Z = 0

/-- Neither `A` nor `R` has small order: `X([8] P) ≠ 0`. -/
def NotSmallOrder (w : Nat → BitVec 64) : Prop :=
  (Strict.times8 (Strict.aff (fe w xAw) (fe w yAw))).X ≠ 0 ∧
    (Strict.times8 (Strict.aff (fe w xRw) (fe w yRw))).X ≠ 0

/-- **Soundness of the Ed25519 circuit.** On every trace satisfying `ed25519Circuit n`, with
`blocks` the `n` sixteen-word blocks at `B0`:

* the first eight block words are the byte-swapped words of the encodings of `R` and `A`;
* `k` (words 4..7) is `SHA-512` of the blocks, read little-endian, modulo `L`;
* `VerifyStatement`: the encodings decode to `A` and `R`, `S < L`, and the ladder of
  `[S] B + [k] (-A)` over the bits of `S` (words 0..3) and `k` ends at `R`;
* `NotSmallOrder`: `[8] A` and `[8] R` are not the identity. -/
theorem ed25519Circuit_sound (n : Nat) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : (ed25519Circuit n).Sat pubIo w) :
    (∀ t, t < 4 → w (B0 + t) = bswap (w (12 + t)) ∧ w (B0 + 4 + t) = bswap (w (8 + t))) ∧
      limbVal w (wordsLin kWords) =
        digestLE (hashBlocks ((List.range n).map fun j => (blockRegs B0 j).map w)) % ModL.ellNat ∧
      VerifyStatement w ∧ NotSmallOrder w := by
  obtain ⟨⟨⟨hh, hv⟩, hsA⟩, hsR⟩ := by
    have := Circuits.ofPiece_sat h
    simp only [Piece.sat_append] at this
    exact this
  exact ⟨((layout n).piece_sound n hh).1, ((layout n).piece_sound n hh).2, verifyPiece_sound hv,
    Strict.strictPoint_sound xAw yAw _ rfl rfl hsA, Strict.strictPoint_sound xRw yRw _ rfl rfl hsR⟩

/-! ## The statement on bytes -/

/-- Little-endian word of up to eight bytes. -/
def leWord (bs : List UInt8) : BitVec 64 := BitVec.ofNat 64 (bs.foldr (fun b acc => b.toNat + 256 * acc) 0)
/-- Big-endian word of up to eight bytes. -/
def beWord (bs : List UInt8) : BitVec 64 := BitVec.ofNat 64 (bs.foldl (fun acc b => 256 * acc + b.toNat) 0)

def chunks8 : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | n + 1, bs => bs.take 8 :: chunks8 n (bs.drop 8)

def leWords (bs : List UInt8) : List (BitVec 64) := (chunks8 (bs.length / 8) bs).map leWord
def beWords (bs : List UInt8) : List (BitVec 64) := (chunks8 (bs.length / 8) bs).map beWord

/-- SHA-512 padding (FIPS 180-4 section 5.1.2): `0x80`, zeros to 112 mod 128, the bit length as
sixteen big-endian bytes. -/
def sha512Pad (m : List UInt8) : List UInt8 :=
  let zeros := (128 - (m.length + 17) % 128) % 128
  m ++ [0x80] ++ List.replicate zeros 0 ++
    (List.range 16).map fun i => UInt8.ofNat ((8 * m.length) / 256 ^ (15 - i))

#guard leWord [1, 2, 3, 4, 5, 6, 7, 8] == 0x0807060504030201#64
#guard beWord [1, 2, 3, 4, 5, 6, 7, 8] == 0x0102030405060708#64
#guard bswap (leWord [1, 2, 3, 4, 5, 6, 7, 8]) == beWord [1, 2, 3, 4, 5, 6, 7, 8]
#guard (sha512Pad [0x61, 0x62, 0x63]).length == 128
#guard beWords (sha512Pad [0x61, 0x62, 0x63]) ==
  [0x6162638000000000#64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x18#64]

/-- The hashed bytes `R || A || M`, padded. -/
def hashedBytes (msg key sig : List UInt8) : List UInt8 := sha512Pad (sig.take 32 ++ key ++ msg)

/-- The public statement of the circuit for `(msg, key, sig)`: `S`, the encodings of `A` and `R`
as little-endian words, the padded blocks as big-endian words. -/
def statement (msg key sig : List UInt8) : List (BitVec 64) :=
  leWords (sig.drop 32) ++ leWords key ++ leWords (sig.take 32) ++ beWords (hashedBytes msg key sig)

/-- **The circuit accepts `sig` on `msg` under `key`**: some trace satisfies the Ed25519 circuit
for the message's block count with these bytes as its public statement. A proof of the circuit
(`dsig_slab::slab_circuit`) for that statement is a proof of this proposition up to the proof
system's soundness error. -/
def Accepts (msg key sig : List UInt8) : Prop :=
  key.length = 32 ∧ sig.length = 64 ∧
    ∃ w, (ed25519Circuit ((hashedBytes msg key sig).length / 128)).Sat (statement msg key sig) w

/-- What acceptance means: the trace's public words are the bytes, and `ed25519Circuit_sound`
holds of it. -/
theorem accepts_sound {msg key sig : List UInt8} (h : Accepts msg key sig) :
    ∃ w, (pubWords ((hashedBytes msg key sig).length / 128)).map w = statement msg key sig ∧
      (∀ t, t < 4 → w (B0 + t) = bswap (w (12 + t)) ∧ w (B0 + 4 + t) = bswap (w (8 + t))) ∧
      limbVal w (wordsLin kWords) =
        digestLE (hashBlocks ((List.range ((hashedBytes msg key sig).length / 128)).map
          fun j => (blockRegs B0 j).map w)) % ModL.ellNat ∧
      VerifyStatement w ∧ NotSmallOrder w := by
  obtain ⟨_, _, w, hw⟩ := h
  exact ⟨w, Circuits.ofPiece_pub hw, ed25519Circuit_sound _ hw⟩

end Dsig.Curves.Ed25519
