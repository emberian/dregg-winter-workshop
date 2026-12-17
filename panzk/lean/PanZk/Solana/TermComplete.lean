import PanZk.Solana.LatticeSlab
import PanZk.Solana.ShaComplete

/-!
# Completeness of one image's lattice term

`LatticeSlab.termRows_sound` says what a trace satisfying one image's rows and BLAKE3
compressions holds. This module states the converse: a trace that holds the image's words, the
term's constants and chunk counters, and the accumulation's carries and sums, satisfies the
term's AND rows and its accumulation block (`term_complete`).

The compressions are the one part stated by a named proposition rather than proved here:
`TreeFill` says that for every image there are values of the words the chunk tree and the root
compressions write (from `rootBase` to `accBase`) under which every compression of `termInsts`
holds, on any trace that holds the image, the constants and the counters. What discharges it is
the run order of `termInsts`: each compression reads only the image, the constants, the counters
and words an earlier compression wrote, and no two compressions write one word (the `#guard`
beside `LatticeSlab.readsWritten` checks both on thirteen lengths).

* `leWord`: the little-endian 32-bit word `j` of an image, zero past its end; `imageOf_of`: a
  trace whose image words carry these holds the image.
* `accCarry`, `accSum`: the carry and sum words of one coordinate update; `accRows_complete`,
  `accBlock_complete`.
* `constRows_complete`, `maskRows_complete`, `xconstRows_complete`.
-/

namespace PanZk.Solana.TermComplete

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabCall (carryWord)
open PanZk.Passkey.Sha256Slab (u u_ofNat wd addRow sumLin)
open PanZk.Solana.LatticeSlab
open PanZk.Solana.Blake3 (iv)
open PanZk.Solana.Blake3Arx (InstSat)
open PanZk.Solana.ShaComplete (carryRow_complete ofU u_ofU)

set_option autoImplicit false

/-! ## The image words -/

/-- Little-endian word `j` of `img`, zero past its end. -/
def leWord (img : List UInt8) (j : Nat) : UInt32 :=
  UInt32.ofNat ((img.getD (4 * j) 0).toNat + 256 * ((img.getD (4 * j + 1) 0).toNat +
    256 * ((img.getD (4 * j + 2) 0).toNat + 256 * (img.getD (4 * j + 3) 0).toNat)))

theorem leWord_byte (img : List UInt8) (j k : Nat) (hk : k < 4) :
    (leWord img j).toNat / 256 ^ k % 256 = (img.getD (4 * j + k) 0).toNat := by
  have a := (img.getD (4 * j) 0).toNat_lt
  have b := (img.getD (4 * j + 1) 0).toNat_lt
  have c := (img.getD (4 * j + 2) 0).toNat_lt
  have d := (img.getD (4 * j + 3) 0).toNat_lt
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp only [leWord, UInt32.toNat_ofNat', Nat.add_zero, Nat.reducePow] <;> omega

theorem getD_past (img : List UInt8) (p : Nat) (hp : img.length ≤ p) : img.getD p 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp]

/-- **The image words hold the image.** -/
theorem imageOf_of (w : Nat → BitVec 64) (ib : Nat) (img : List UInt8)
    (h : ∀ j, 4 * j < img.length → u (w (ib + j)) = leWord img j) :
    imageOf w ib img.length = img := by
  apply List.ext_getElem (by rw [imageOf_length])
  intro p h1 h2
  simp only [imageOf, List.getElem_map, List.getElem_range]
  rw [h (p / 4) (by omega), leWord_byte _ _ _ (Nat.mod_lt _ (by decide)),
    show 4 * (p / 4) + p % 4 = p by omega]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- The last word of an image whose length is not a multiple of four has no bytes past the end. -/
theorem leWord_last_lt (img : List UInt8) (hm : img.length % 4 ≠ 0) :
    (leWord img (img.length / 4)).toNat < 2 ^ (8 * (img.length % 4)) := by
  have a := (img.getD (4 * (img.length / 4)) 0).toNat_lt
  have b := (img.getD (4 * (img.length / 4) + 1) 0).toNat_lt
  have c := (img.getD (4 * (img.length / 4) + 2) 0).toNat_lt
  have z : ∀ k, img.length ≤ 4 * (img.length / 4) + k → (img.getD (4 * (img.length / 4) + k) 0).toNat = 0 :=
    fun k hk => by rw [getD_past _ _ hk]; rfl
  have r : img.length % 4 = 1 ∨ img.length % 4 = 2 ∨ img.length % 4 = 3 := by omega
  rcases r with r | r | r <;> rw [r]
  · have := z 1 (by omega); have := z 2 (by omega); have := z 3 (by omega)
    simp only [leWord, UInt32.toNat_ofNat']; omega
  · have := z 2 (by omega); have := z 3 (by omega)
    simp only [leWord, UInt32.toNat_ofNat']; omega
  · have := z 3 (by omega)
    simp only [leWord, UInt32.toNat_ofNat']; omega

/-! ## Constants, mask and counters -/

theorem constRows_complete (cb : Nat) (w : Nat → BitVec 64)
    (hs : ∀ v, v < constCount → w (cb + v) = BitVec.ofNat 64 v)
    (hi : ∀ k, k < 8 → w (cb + constCount + k) = BitVec.ofNat 64 (iv[k]!).toNat) :
    ∀ r ∈ constRows cb, r.Sat w := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    rw [eqLin_sat_iff, eval_word, eval_const, hs v (List.mem_range.1 hv)]
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    rw [eqLin_sat_iff, eval_word, eval_const, hi k (List.mem_range.1 hk)]

theorem maskRows_complete (ib : Nat) (img : List UInt8) (w : Nat → BitVec 64)
    (h0 : w (ib + img.length / 4) = ofU (leWord img (img.length / 4)))
    (h1 : w (ib + img.length / 4 + 1) = ofU (leWord img (img.length / 4))) :
    ∀ r ∈ maskRows ib img.length, r.Sat w := by
  intro r hr
  unfold maskRows at hr
  split at hr
  · cases hr
  · next hm =>
    rw [List.mem_singleton.1 hr]
    simp only [SlabAndRow.Sat, wd, eval_word, eval_const]
    rw [h0, h1, BitVec.xor_eq_zero_iff]
    apply BitVec.eq_of_toNat_eq
    have lt := leWord_last_lt img hm
    have p : 2 ^ (8 * (img.length % 4)) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
    have pos := Nat.two_pow_pos (8 * (img.length % 4))
    rw [BitVec.toNat_and, ofU, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show (leWord img (img.length / 4)).toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 ^ (8 * (img.length % 4)) - 1 < 2 ^ 64 by omega),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt lt]

theorem xconstRows_complete (xb chunks : Nat) (w : Nat → BitVec 64)
    (h : ∀ t, t < chunks → w (xb + t) = BitVec.ofNat 64 t) : ∀ r ∈ xconstRows xb chunks, r.Sat w := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  rw [eqLin_sat_iff, eval_word, eval_const, h t (List.mem_range.1 ht)]

/-! ## The accumulation -/

/-- The carry word of `a + x` (`add`) or of `a + ~x + 1`. -/
def accCarry (add : Bool) (a x : BitVec 64) : BitVec 64 :=
  if add then carryWord a x false else carryWord a (~~~x) true

/-- The sum word: `a + x` or `a - x`, modulo `2^64`, as the rows write it. -/
def accSum (add : Bool) (a x : BitVec 64) : BitVec 64 :=
  if add then a ^^^ x ^^^ (accCarry add a x <<< 1)
  else (a ^^^ ~~~x) ^^^ ((accCarry add a x <<< 1) ^^^ 1#64)

theorem accRows_complete (add : Bool) (a : Nat) (x : SlabLin) (c s : Nat) (w : Nat → BitVec 64)
    (hc : w c = accCarry add (w a) (x.eval w)) (hs : w s = accSum add (w a) (x.eval w)) :
    ∀ r ∈ accRows add a x c s, r.Sat w := by
  cases add with
  | true =>
    simp only [accRows, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false]
    rintro r (rfl | rfl)
    · refine carryRow_complete (fun i hi => by rw [eval_zero]; exact zero_bits i hi) ?_
      rw [hc, eval_word, eval_zero]; rfl
    · rw [eqLin_sat_iff, eval_word, hs]
      simp only [sumLin, eval_xor, eval_word, eval_sl1, accSum, ↓reduceIte, hc]
  | false =>
    simp only [accRows, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false]
    rintro r (rfl | rfl)
    · refine carryRow_complete (fun i hi => by rw [eval_const]; exact one_bits i hi) ?_
      rw [hc, eval_word, eval_const, eval_not]; rfl
    · rw [eqLin_sat_iff, eval_word, hs]
      simp only [eval_xor, eval_word, eval_sl1, eval_not, eval_const, accSum, Bool.false_eq_true,
        ↓reduceIte, hc]
      rfl

/-- **The accumulation block holds** when the carry and sum words of every coordinate are those
of its accumulator word and its root output coordinate. -/
theorem accBlock_complete (add : Bool) (A : Nat × Nat) (n c : Nat) (w : Nat → BitVec 64)
    (h : ∀ i (hi : i < 1024),
      w (c + 2 * i) = accCarry add (w (accAt A ⟨i, hi⟩)) ((coordLin n i).eval w) ∧
      w (c + 2 * i + 1) = accSum add (w (accAt A ⟨i, hi⟩)) ((coordLin n i).eval w)) :
    ∀ r ∈ (accBlock add A n c).unrollAnd, r.Sat w := by
  intro row hrow
  obtain ⟨r, hr, hrow⟩ := List.mem_flatMap.1 hrow
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hrow
  have hr : r < 512 := by simpa [accBlock] using List.mem_range.1 hr
  rw [Dsig.Compiler.SlabGadgets.UniformRowBlock.instAnd_sat]
  have v : ∀ k off st, (accBlock add A n c).refs[k]? = some (.affine off st) →
      (accBlock add A n c).view r w k = w (off + r * st) := by
    intro k off st e
    simp [UniformRowBlock.view, e, BlockRef.value]
  have e0 := h (2 * r) (by omega)
  have e1 := h (2 * r + 1) (by omega)
  have x0 : (coordLin n (2 * r)).eval w = w (n + r * 1) := by
    simp only [coordLin, show 2 * r % 2 = 0 by omega, ↓reduceIte, eval_word, xofLoc, compWords]
    congr 1; omega
  have x1 : (coordLin n (2 * r + 1)).eval w = SlabShiftOp.eval (.srl 16) (w (n + r * 1)) := by
    simp only [coordLin, show (2 * r + 1) % 2 = 1 by omega, show ¬ (1 = 0) by omega, ↓reduceIte,
      eval_shift, xofLoc, compWords]
    congr 2; omega
  have a0 : accAt A ⟨2 * r, by omega⟩ = A.1 + r * (2 * A.2) := by simp only [accAt]; ac_rfl
  have a1 : accAt A ⟨2 * r + 1, by omega⟩ = A.1 + A.2 + r * (2 * A.2) := by
    simp only [accAt]; rw [Nat.mul_add, Nat.mul_one]; ac_rfl
  rcases List.mem_append.1 ht with ht | ht
  · refine accRows_complete add 0 (wd 2) 3 4 _ ?_ ?_ t ht
    · rw [v 3 c 4 rfl, v 0 A.1 (2 * A.2) rfl, eval_word, v 2 n 1 rfl, ← a0, ← x0,
        show c + r * 4 = c + 2 * (2 * r) by omega]
      exact e0.1
    · rw [v 4 (c + 1) 4 rfl, v 0 A.1 (2 * A.2) rfl, eval_word, v 2 n 1 rfl, ← a0, ← x0,
        show c + 1 + r * 4 = c + 2 * (2 * r) + 1 by omega]
      exact e0.2
  · refine accRows_complete add 1 (SlabLin.shift 2 (.srl 16)) 5 6 _ ?_ ?_ t ht
    · rw [v 5 (c + 2) 4 rfl, v 1 (A.1 + A.2) (2 * A.2) rfl, eval_shift, v 2 n 1 rfl, ← a1, ← x1,
        show c + 2 + r * 4 = c + 2 * (2 * r + 1) by omega]
      exact e1.1
    · rw [v 6 (c + 3) 4 rfl, v 1 (A.1 + A.2) (2 * A.2) rfl, eval_shift, v 2 n 1 rfl, ← a1, ← x1,
        show c + 3 + r * 4 = c + 2 * (2 * r + 1) + 1 by omega]
      exact e1.2

/-! ## The compressions of one image -/

/-- What the compressions of an image read outside the words they write: the constants, the
image words and the chunk counters, in their low 32 bits. -/
structure TermBase (len : Nat) (w : Nat → BitVec 64) (b : Nat) (img : List UInt8) : Prop where
  consts : Consts w b
  image : ∀ j, 4 * j < len → u (w (imageBase b + j)) = leWord img j
  ctr : ∀ t, t < chunkCount len → u (w (xconstBase len b + t)) = UInt32.ofNat t

/-- **The compressions of every image can be filled in.** There are values of the words the
chunk tree and the root compressions write under which every compression of `termInsts` holds,
on every trace holding the image, the constants and the chunk counters. Who discharges it: the
run order of `termInsts` (each compression reads the image, the constants, the counters and
words an earlier one wrote; each word from `rootBase` to `accBase` is written once), proved for
every length; the `#guard` beside `LatticeSlab.readsWritten` checks it on thirteen lengths. -/
def TreeFill : Prop :=
  ∃ fill : Nat → Nat → List UInt8 → Nat → BitVec 64,
    ∀ (len b : Nat) (img : List UInt8), 0 < len → len ≤ 2 ^ 32 → img.length = len →
      ∀ w : Nat → BitVec 64, TermBase len w b img →
        (∀ k, rootBase len b ≤ k → k < accBase len b → w k = fill len b img k) →
        ∀ x ∈ termInsts len b, InstSat w x

/-- The words of one term a trace must hold, beside the compressions' and the accumulation's. -/
structure TermWords (len : Nat) (w : Nat → BitVec 64) (b : Nat) (img : List UInt8) : Prop where
  small : ∀ v, v < constCount → w (b + v) = BitVec.ofNat 64 v
  ivw : ∀ k, k < 8 → w (b + constCount + k) = BitVec.ofNat 64 (iv[k]!).toNat
  image : ∀ j, j ≤ len / 4 → w (imageBase b + j) = ofU (leWord img j)
  last : w (imageBase b + len / 4 + 1) = ofU (leWord img (len / 4))
  ctr : ∀ t, t < chunkCount len → w (xconstBase len b + t) = BitVec.ofNat 64 t

theorem TermWords.base {len : Nat} {w : Nat → BitVec 64} {b : Nat} {img : List UInt8}
    (h : TermWords len w b img) : TermBase len w b img where
  consts := ⟨fun v hv => by rw [h.small v hv, u_ofNat],
    fun k => by
      rw [h.ivw k.val k.isLt, u_ofNat, UInt32.ofNat_toNat, getElem!_pos iv k.val k.isLt]
      rfl⟩
  image := fun j hj => by rw [h.image j (by omega), u_ofU]
  ctr := fun t ht => by rw [h.ctr t ht, u_ofNat]

/-- **One term is satisfied.** A trace holding the term's words, the compressions' values given
by `TreeFill`, and the carry and sum words of every coordinate, satisfies the term's fixed rows,
its accumulation block and its compressions. -/
theorem term_complete (htree : TreeFill) : ∃ fill : Nat → Nat → List UInt8 → Nat → BitVec 64,
    ∀ (len : Nat) (add : Bool) (A : Nat × Nat) (b : Nat) (img : List UInt8), 0 < len →
      len ≤ 2 ^ 32 → img.length = len → ∀ w : Nat → BitVec 64, TermWords len w b img →
      (∀ k, rootBase len b ≤ k → k < accBase len b → w k = fill len b img k) →
      (∀ i (hi : i < 1024),
        w (accBase len b + 2 * i) =
          accCarry add (w (accAt A ⟨i, hi⟩)) ((coordLin (rootBase len b) i).eval w) ∧
        w (accBase len b + 2 * i + 1) =
          accSum add (w (accAt A ⟨i, hi⟩)) ((coordLin (rootBase len b) i).eval w)) →
      (∀ r ∈ termFixed len b, r.Sat w) ∧ (∀ r ∈ (termBlock len add A b).unrollAnd, r.Sat w) ∧
        (∀ x ∈ termInsts len b, InstSat w x) := by
  obtain ⟨fill, hfill⟩ := htree
  refine ⟨fill, fun len add A b img hl hl' himg w hw hf hacc => ⟨?_, ?_, ?_⟩⟩
  · intro r hr
    simp only [termFixed, List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · exact constRows_complete b w hw.small hw.ivw r hr
    · subst himg
      exact maskRows_complete (imageBase b) img w (hw.image _ (Nat.le_refl _)) hw.last r hr
    · exact xconstRows_complete _ _ w hw.ctr r hr
  · exact accBlock_complete add A (rootBase len b) (accBase len b) w hacc
  · exact hfill len b img hl hl' himg w hw.base hf

#assert_std_axioms imageOf_of maskRows_complete accRows_complete accBlock_complete term_complete

end PanZk.Solana.TermComplete
