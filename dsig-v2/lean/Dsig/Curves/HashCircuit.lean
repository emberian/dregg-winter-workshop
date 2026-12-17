import Dsig.Curves.Spec

/-!
# `Dsig.Curves.HashCircuit` — the binary half of the linked Ed25519 route

`hashCircuit ns` hashes, for `n` signatures with block counts `ns`, each `R ‖ A ‖ msg_i` with
SHA-512 and reduces the digest modulo `L`, without the curve verification: one
`Ed25519.HashLayout.piece` per signature. The prime-field sidecar (`Dsig.Sidecar.Ed25519`) does
the curve arithmetic on the same `A_enc`, `R_enc` and `k`, which a MAC over `GF(2^128)` ties to
this circuit's words (`Dsig.Sidecar.Link`).

## Words

| words | contents |
|---|---|
| `8 i .. 8 i + 3` | the encoding of `A_i` as little-endian words (recipe inputs) |
| `8 i + 4 .. 8 i + 7` | the encoding of `R_i` |
| from `8 n` | one section per signature: `k_i` (four words), the `16 n_i` block words (public, big-endian, as SHA-512 reads them), then the hashing's scratch words |

The public words are every signature's block words in order; hint `blockHint` reads block word
`k` of that concatenation (the prover's `blocks`), so a section's hints start at the number of
block words before it.

`hashCircuit_sound`: every section's hashing holds (`HashLayout.piece_sound`).
`accepts_sound` on bytes: when the public statement is the padded `R_i ‖ A_i ‖ msg_i` of each
signature, the words of `A_i` and `R_i` have the little-endian values of the 32-byte key and
encoding, and `k_i` is `Spec.challenge`.
-/

namespace Dsig.Curves.HashCircuit

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Curves Dsig.Curves.Ed25519
open Dsig.Curves.Spec

set_option autoImplicit false

/-! ## Byte swaps and byte strings -/

theorem m16_bit : ∀ k (h : k < 64), m16[k] = decide (k % 32 < 16) := by decide
theorem m16'_bit : ∀ k (h : k < 64), m16'[k] = decide (16 ≤ k % 32) := by decide
theorem m8_bit : ∀ k (h : k < 64), m8[k] = decide (k % 16 < 8) := by decide
theorem m8'_bit : ∀ k (h : k < 64), m8'[k] = decide (8 ≤ k % 16) := by decide

set_option linter.unusedSimpArgs false in
/-- Bit `i` of `bswap x` is bit `i mod 8` of byte `7 - i / 8` of `x`. -/
theorem bswap_bit (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (bswap x).getLsbD i = x.getLsbD (8 * (7 - i / 8) + i % 8) := by
  obtain ⟨q, r, rfl, hr⟩ : ∃ q r, i = 8 * q + r ∧ r < 8 := ⟨i / 8, i % 8, by omega, by omega⟩
  have hq : q < 8 := by omega
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [bswap, BitVec.getLsbD_rotateRight, m16_bit, m16'_bit, m8_bit, m8'_bit]

theorem bswap_bswap (x : BitVec 64) : bswap (bswap x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bswap_bit _ _ hi, bswap_bit _ _ (by omega)]
  congr 1
  omega

theorem bswap_inj {x y : BitVec 64} (h : bswap x = bswap y) : x = y := by
  rw [← bswap_bswap x, h, bswap_bswap]

theorem leNat_testBit : ∀ (c : List UInt8) (i : Nat),
    (leNat c).testBit i = (c.getD (i / 8) 0).toNat.testBit (i % 8)
  | [], i => by simp [leNat]
  | b :: c, i => by
    have ih := leNat_testBit c (i - 8)
    have e : leNat (b :: c) = 2 ^ 8 * leNat c + b.toNat := by
      simp only [leNat, List.foldr_cons]; omega
    rw [e, Nat.testBit_two_pow_mul_add _ b.toNat_lt]
    by_cases h : i < 8
    · simp only [h, ↓reduceIte, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, List.getD_cons_zero]
    · simp only [h, ↓reduceIte, ih]
      have e1 : i / 8 = (i - 8) / 8 + 1 := by omega
      have e2 : i % 8 = (i - 8) % 8 := by omega
      rw [e1, e2, List.getD_cons_succ]

theorem leWord_eq (c : List UInt8) : leWord c = BitVec.ofNat 64 (leNat c) := rfl

theorem beWord_eq (c : List UInt8) : beWord c = leWord c.reverse := by
  simp only [beWord, leWord, List.foldr_reverse]
  congr 1
  apply congrArg (fun f => List.foldl f 0 c)
  funext acc b
  omega

/-- The byte swap of a big-endian word of eight bytes is their little-endian word. -/
theorem bswap_beWord (c : List UInt8) (hc : c.length = 8) : bswap (beWord c) = leWord c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bswap_bit _ _ hi, beWord_eq, leWord_eq, leWord_eq, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    leNat_testBit, leNat_testBit]
  have hr : c.reverse.getD ((8 * (7 - i / 8) + i % 8) / 8) 0 = c.getD (i / 8) 0 := by
    have h1 : (8 * (7 - i / 8) + i % 8) / 8 = 7 - i / 8 := by omega
    have hl : 7 - i / 8 < c.reverse.length := by simp [hc]; omega
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, List.getElem_reverse,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some, hc]
    congr 1; omega
  rw [hr]
  have h2 : (8 * (7 - i / 8) + i % 8) % 8 = i % 8 := by omega
  rw [h2]
  simp [hi, show 8 * (7 - i / 8) + i % 8 < 64 by omega]

theorem chunks8_getD : ∀ (k : Nat) (bs : List UInt8) (i : Nat), i < k →
    (chunks8 k bs).getD i [] = (bs.drop (8 * i)).take 8
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, bs, 0, _ => by simp [chunks8]
  | k + 1, bs, i + 1, h => by
    simp only [chunks8, List.getD_cons_succ]
    rw [chunks8_getD k (bs.drop 8) i (by omega), List.drop_drop]
    congr 2; omega

theorem leWords_getD (bs : List UInt8) (i : Nat) (hi : i < bs.length / 8) :
    (leWords bs).getD i 0 = leWord ((bs.drop (8 * i)).take 8) := by
  have hl : i < (chunks8 (bs.length / 8) bs).length := by rw [chunks8_length]; exact hi
  have := chunks8_getD _ bs i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at this
  simp [leWords, List.getD_eq_getElem?_getD, hl, this]

theorem beWords_getD (bs : List UInt8) (i : Nat) (hi : i < bs.length / 8) :
    (beWords bs).getD i 0 = beWord ((bs.drop (8 * i)).take 8) := by
  have hl : i < (chunks8 (bs.length / 8) bs).length := by rw [chunks8_length]; exact hi
  have := chunks8_getD _ bs i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at this
  simp [beWords, List.getD_eq_getElem?_getD, hl, this]

theorem take_drop_mid {α : Type} (a b c : List α) (i k : Nat) (hi : i + k ≤ b.length) :
    ((a ++ (b ++ c)).drop (a.length + i)).take k = (b.drop i).take k := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    show a.length + i - a.length = i by omega, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

/-- Four words whose byte swaps are the big-endian words of 32 bytes have those bytes'
little-endian value. -/
theorem enc_val (w : Nat → BitVec 64) (x : Nat) (e : List UInt8) (he : e.length = 32)
    (h : ∀ t, t < 4 → bswap (w (x + t)) = beWord ((e.drop (8 * t)).take 8)) :
    limbVal w (wordsLin [x, x + 1, x + 2, x + 3]) = leNat e := by
  have hw : ∀ t, t < 4 → w (x + t) = (leWords e).getD t 0 := by
    intro t ht
    rw [leWords_getD e t (by omega), ← bswap_beWord _ (by simp [he]; omega), ← h t ht, bswap_bswap]
  have hlen : (leWords e).length = 4 := by simp [leWords_length, he]
  have hl : [x, x + 1, x + 2, x + 3].map w = leWords e := by
    apply List.ext_getElem (by simp [hlen])
    intro t h1 _
    have ht : t < 4 := by simpa using h1
    have := hw t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [← this]
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [limbVal_eq_wordsVal, hl, wordsVal_leWords _ (by simp [he])]

/-! ## The circuit -/

/-- Signature `i` hashed as `n` blocks: encodings at `8 i`, section at `base`, its block words
from index `off` of the concatenation. -/
def sigLayout (i base off n : Nat) : HashLayout := ⟨8 * i, 8 * i + 4, base, base + 4, base + 4 + 16 * n, off⟩

/-- The layouts of the signatures with block counts `ns`, each with its block count. -/
def layouts : List Nat → Nat → Nat → Nat → List (HashLayout × Nat)
  | [], _, _, _ => []
  | n :: ns, i, base, off =>
    (sigLayout i base off n, n) :: layouts ns (i + 1) ((sigLayout i base off n).hashEnd n) (off + 16 * n)

/-- The first word after the last section. -/
def endWord : List Nat → Nat → Nat → Nat → Nat
  | [], _, base, _ => base
  | n :: ns, i, base, off => endWord ns (i + 1) ((sigLayout i base off n).hashEnd n) (off + 16 * n)

variable (ns : List Nat)

def lays : List (HashLayout × Nat) := layouts ns 0 (8 * ns.length) 0

def numWords : Nat := endWord ns 0 (8 * ns.length) 0

def piece : Piece := (lays ns).foldr (fun p acc => p.1.piece p.2 ++ acc) Piece.empty

/-- Every signature's block words, in order. -/
def pubWords : List Nat := (lays ns).flatMap fun p => (List.range (16 * p.2)).map (p.1.b + ·)

/-- **The hashing circuit for signatures with block counts `ns`.** -/
def hashCircuit : Circuits.CurveCircuit := Circuits.ofPiece (numWords ns) (pubWords ns) (piece ns)

/-- Its witness recipe: the inputs are the encodings of `A` and `R` of every signature. -/
def hashRecipe : ByteArray := Circuits.encodeRecipe (numWords ns) (8 * ns.length) (piece ns).steps

theorem layouts_length : ∀ (ns : List Nat) (i base off : Nat), (layouts ns i base off).length = ns.length
  | [], _, _, _ => rfl
  | _ :: ns, _, _, _ => by simp [layouts, layouts_length ns]

theorem layouts_snd : ∀ (ns : List Nat) (i base off : Nat), (layouts ns i base off).map Prod.snd = ns
  | [], _, _, _ => rfl
  | _ :: ns, _, _, _ => by simp [layouts, layouts_snd ns]

/-- **Soundness of the hashing circuit.** On every trace satisfying `hashCircuit ns`, every
section's hashing holds: for each signature's layout `L` and block count `n`, the first eight
block words are the byte-swapped encodings of `R` and `A`, and `k` is `SHA-512` of the blocks,
read little-endian, modulo `L`. -/
theorem hashCircuit_sound {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (h : (hashCircuit ns).Sat pubIo w) :
    (pubWords ns).map w = pubIo ∧ ∀ p ∈ lays ns, (p.1.piece p.2).Sat w :=
  ⟨Circuits.ofPiece_pub h, foldr_sat (fun p : HashLayout × Nat => p.1.piece p.2) w _ (Circuits.ofPiece_sat h)⟩

/-! ## The statement on bytes -/

/-- A signature's public part: the message, the 32-byte key and the 32-byte encoding of `R`. -/
abbrev Signed := List UInt8 × List UInt8 × List UInt8

/-- `R ‖ A ‖ msg`, padded. -/
def hashedOf (s : Signed) : List UInt8 := hashedBytes s.1 s.2.1 s.2.2

def counts (sigs : List Signed) : List Nat := sigs.map fun s => (hashedOf s).length / 128

/-- The public statement: every signature's padded blocks as big-endian words. -/
def statement (sigs : List Signed) : List (BitVec 64) := sigs.flatMap fun s => beWords (hashedOf s)

/-- **The hashing circuit accepts the signatures' public parts**: the keys and encodings have 32
bytes, and some trace satisfies `hashCircuit` with their padded blocks as its public words. -/
def Accepts (sigs : List Signed) : Prop :=
  (∀ s ∈ sigs, s.2.1.length = 32 ∧ s.2.2.length = 32) ∧ ∃ w, (hashCircuit (counts sigs)).Sat (statement sigs) w

def aWords (L : HashLayout) : List Nat := [L.a, L.a + 1, L.a + 2, L.a + 3]
def rWords (L : HashLayout) : List Nat := [L.r, L.r + 1, L.r + 2, L.r + 3]

/-- The layout of signature `j`. -/
def layoutOf (ns : List Nat) (j : Nat) : HashLayout := ((lays ns).getD j (⟨0, 0, 0, 0, 0, 0⟩, 0)).1

/-- What one section establishes on bytes, given its public blocks. -/
def SectionBytes (w : Nat → BitVec 64) (L : HashLayout) (s : Signed) : Prop :=
  limbVal w (wordsLin (aWords L)) = leNat s.2.1 ∧ limbVal w (wordsLin (rWords L)) = leNat s.2.2 ∧
    limbVal w (wordsLin L.kWords) = challenge s.1 s.2.1 s.2.2

theorem hashedOf_eq (s : Signed) (hr : s.2.2.length = 32) :
    hashedOf s = s.2.2 ++ s.2.1 ++ s.1 ++ ([0x80] ++ List.replicate ((128 - ((s.2.2 ++ s.2.1 ++ s.1).length + 17) % 128) % 128) 0 ++
      (List.range 16).map fun i => UInt8.ofNat ((8 * (s.2.2 ++ s.2.1 ++ s.1).length) / 256 ^ (15 - i))) := by
  simp only [hashedOf, hashedBytes, sha512Pad, List.take_of_length_le (Nat.le_of_eq hr), List.append_assoc]

theorem section_bytes (w : Nat → BitVec 64) (L : HashLayout) (s : Signed)
    (hk : s.2.1.length = 32) (hr : s.2.2.length = 32) (hp : (L.piece ((hashedOf s).length / 128)).Sat w)
    (hb : ((List.range (16 * ((hashedOf s).length / 128))).map (L.b + ·)).map w = beWords (hashedOf s)) :
    SectionBytes w L s := by
  obtain ⟨hra, hkv⟩ := L.piece_sound _ hp
  have hm := sha512Pad_length (s.2.2.take 32 ++ s.2.1 ++ s.1)
  have hlen : (hashedOf s).length = 64 + s.1.length + 17 +
      (128 - ((s.2.2 ++ s.2.1 ++ s.1).length + 17) % 128) % 128 := by
    rw [hashedOf_eq s hr]; simp [hk, hr]; omega
  have hn : 1 ≤ (hashedOf s).length / 128 := by
    have : (hashedOf s).length % 128 = 0 := hm
    omega
  have blk : ∀ j, j < 8 → w (L.b + j) = beWord (((hashedOf s).drop (8 * j)).take 8) := by
    intro j hj
    rw [← beWords_getD _ j (by omega), map_range_getD hb (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · apply enc_val w L.a s.2.1 hk
    intro t ht
    rw [← (hra t ht).2, Nat.add_assoc, blk (4 + t) (by omega), hashedOf_eq s hr]
    congr 1
    rw [show 8 * (4 + t) = s.2.2.length + 8 * t by omega]
    simp only [List.append_assoc]
    exact take_drop_mid _ _ _ _ _ (by omega)
  · apply enc_val w L.r s.2.2 hr
    intro t ht
    rw [← (hra t ht).1, blk t (by omega), hashedOf_eq s hr]
    congr 1
    rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp [hr]; omega)]
  · rw [hkv, challenge, blocks_of_pub w L.b _ hb]
    rfl

theorem flatMap_getElem {α β γ : Type} (f : α → List γ) (g : β → List γ) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (∀ j (h1 : j < xs.length) (h2 : j < ys.length), (f xs[j]).length = (g ys[j]).length) →
      xs.flatMap f = ys.flatMap g → ∀ j (h1 : j < xs.length) (h2 : j < ys.length), f xs[j] = g ys[j]
  | [], _, _, _, _, j, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, [], hl, _, _, _, _, _ => by simp at hl
  | x :: xs, y :: ys, hl, hlen, h, j, h1, h2 => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h0, hrest⟩ := List.append_inj h (hlen 0 (by simp) (by simp))
    cases j with
    | zero => exact h0
    | succ j =>
      exact flatMap_getElem f g xs ys (by simpa using hl)
        (fun k k1 k2 => hlen (k + 1) (by simpa using k1) (by simpa using k2)) hrest j
        (by simpa using h1) (by simpa using h2)

/-- **The hashing circuit on bytes.** Every trace satisfying the circuit with the signatures'
padded blocks as public words has, for every signature `j`, the little-endian values of its key
and its encoding of `R` in the words of `A_j` and `R_j`, and
`k_j = SHA-512(R_j ‖ A_j ‖ msg_j) mod L` (`Spec.challenge`) in its words of `k`. -/
theorem sat_bytes {sigs : List Signed} {w : Nat → BitVec 64}
    (hl : ∀ s ∈ sigs, s.2.1.length = 32 ∧ s.2.2.length = 32)
    (hw : (hashCircuit (counts sigs)).Sat (statement sigs) w) :
    ∀ j (hj : j < sigs.length), SectionBytes w (layoutOf (counts sigs) j) sigs[j] := by
  intro j hj
  obtain ⟨hpub, hsec⟩ := hashCircuit_sound _ hw
  have hlen : (lays (counts sigs)).length = sigs.length := by simp [lays, layouts_length, counts]
  have hj' : j < (lays (counts sigs)).length := by rw [hlen]; exact hj
  have hsnd : ∀ k (h1 : k < (lays (counts sigs)).length) (h2 : k < sigs.length),
      (lays (counts sigs))[k].2 = (hashedOf sigs[k]).length / 128 := by
    intro k h1 h2
    have e := List.getElem_of_eq (layouts_snd (counts sigs) 0 (8 * (counts sigs).length) 0)
      (i := k) (by simpa [lays] using h1)
    simp only [List.getElem_map, counts] at e
    simpa [lays, counts] using e
  have hlay : layoutOf (counts sigs) j = (lays (counts sigs))[j].1 := by
    simp [layoutOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  rw [pubWords, List.map_flatMap, statement] at hpub
  have hb := flatMap_getElem _ _ _ _ hlen (fun k k1 k2 => by
      simp only [List.length_map, List.length_range, beWords_length, hsnd k k1 k2]
      have := sha512Pad_length (sigs[k].2.2.take 32 ++ sigs[k].2.1 ++ sigs[k].1)
      simp only [hashedOf, hashedBytes] at this ⊢
      omega) hpub j hj' hj
  have hsj := hsnd j hj' hj
  have hp := hsec _ (List.getElem_mem hj')
  rw [hsj] at hp hb
  rw [hlay]
  exact section_bytes w _ sigs[j] (hl _ (List.getElem_mem hj)).1 (hl _ (List.getElem_mem hj)).2 hp hb

/-- What acceptance means: some trace satisfies the circuit and has `SectionBytes` for every
signature (`sat_bytes`). -/
theorem accepts_sound {sigs : List Signed} (h : Accepts sigs) :
    ∃ w, (hashCircuit (counts sigs)).Sat (statement sigs) w ∧
      ∀ j (hj : j < sigs.length), SectionBytes w (layoutOf (counts sigs) j) sigs[j] :=
  let ⟨hl, w, hw⟩ := h
  ⟨w, hw, sat_bytes hl hw⟩

end Dsig.Curves.HashCircuit
