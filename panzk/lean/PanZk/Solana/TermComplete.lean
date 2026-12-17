import PanZk.Solana.LatticeSlab
import PanZk.Solana.ShaComplete

/-!
# Completeness of one image's lattice term

`LatticeSlab.termRows_sound` says what a trace satisfying one image's rows and BLAKE3
compressions holds. This module states the converse: a trace that holds the image's words, the
term's constants and chunk counters, its packed root words and the accumulation's carries and
sums satisfies the term's AND rows, its accumulation block and its root compressions
(`StepComplete.term_of_val_at`).

The compressions are the one part stated by a named proposition rather than proved here:
`TreeFill` says that for every image there are values of the words the chunk tree writes (from
`levelBase` to `accBase`) under which every compression of `termInsts` holds, on any trace that
holds the image, the constants and the counters. What discharges it is
the run order of `termInsts`: each compression reads only the image, the constants, the counters
and words an earlier compression wrote, and no two compressions write one word (the `#guard`
beside `LatticeSlab.readsWritten` checks both on thirteen lengths).

* `leWord`: the little-endian 32-bit word `j` of an image, zero past its end; `imageOf_of`: a
  trace whose image words carry these holds the image.
* `constRows_complete`, `maskRows_complete`, `xconstRows_complete`.
* `packVals`, `rootVals`, `root_complete`: the packed root inputs and outputs from the values of the
  words the root output names (`locVal`); the accumulation's are `LatticePack.laneCarry`,
  `laneSum` and `laneBlock_complete`.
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

/-! ## The words a term reads outside the ones it writes -/

/-- A constant, an image word or a chunk counter: what one image's compressions read besides the
words they write. -/
def InBase (len cb b r : Nat) : Prop :=
  (cb ≤ r ∧ r < cb + constWords) ∨ (imageBase b ≤ r ∧ 4 * (r - imageBase b) < len) ∨
    (xconstBase len b ≤ r ∧ r < xconstBase len b + chunkCount len)

/-- Their values: the constants at `cb`, the image's words, the counters. -/
def baseVal (len cb b : Nat) (img : List UInt8) (k : Nat) : BitVec 64 :=
  if cb ≤ k ∧ k < cb + constCount then BitVec.ofNat 64 (k - cb)
  else if cb + constCount ≤ k ∧ k < cb + constCount + 8 then
    BitVec.ofNat 64 (PanZk.Solana.Blake3.iv[k - (cb + constCount)]!).toNat
  else if imageBase b ≤ k ∧ 4 * (k - imageBase b) < len then ofU (leWord img (k - imageBase b))
  else BitVec.ofNat 64 (k - xconstBase len b)

/-- The values of the words the root output names: the tree's from `fill`, the rest from
`baseVal`. -/
def locVal (fill : Nat → BitVec 64) (len cb b : Nat) (img : List UInt8) (k : Nat) : BitVec 64 :=
  if levelBase len b ≤ k ∧ k < accBase len b then fill k else baseVal len cb b img k

/-- The words the root output names: its chaining value, then its message block. -/
def outLocs (ol : OutLoc) : List Nat := List.ofFn ol.cv ++ List.ofFn ol.msg

/-! ## The packed root compressions -/

open PanZk.Solana.LatticePack (packW packRow_complete pinstSat_of PInstSat pinst)
open Dsig.Compiler.SlabCall (packList unpackList)

/-- Packed root input `q` (`q < 13`) of the output `ol`, from the values `V` of its words. -/
def packVals (V : Nat → BitVec 64) (ol : OutLoc) (q : Nat) : BitVec 64 :=
  if h : q < 4 then packW (V (ol.cv ⟨2 * q, by omega⟩)) (V (ol.cv ⟨2 * q + 1, by omega⟩))
  else if h' : q < 12 then packW (V (ol.msg ⟨2 * (q - 4), by omega⟩)) (V (ol.msg ⟨2 * (q - 4) + 1, by omega⟩))
  else lfVal ol

/-- The input words of root compression `t`. -/
def rootIn (V : Nat → BitVec 64) (ol : OutLoc) (t : Nat) : List (BitVec 64) :=
  (List.range 12).map (packVals V ol) ++ [BitVec.ofNat 64 t, packVals V ol 12]

/-- Root output word `r`: word `r mod 8` of compression `r / 8`, packed. -/
def rootVals (V : Nat → BitVec 64) (ol : OutLoc) (r : Nat) : BitVec 64 :=
  (packList (PanZk.Solana.Blake3Arx.prog.eval (unpackList (rootIn V ol (r / 8))))).getD (r % 8) 0

theorem packList_length8 (v : List (BitVec 32)) (h : v.length = 16) : (packList v).length = 8 := by
  have : ∀ (n : Nat) (v : List (BitVec 32)), v.length = 2 * n → (packList v).length = n := by
    intro n
    induction n with
    | zero => intro v hv; cases v with
      | nil => rfl
      | cons _ _ => simp at hv
    | succ n ih =>
      intro v hv
      match v, hv with
      | a :: b :: rest, hv =>
        simp only [packList, List.length_cons]
        rw [ih rest (by simp at hv; omega)]
  exact this 8 v (by omega)

/-- **The packed root inputs and compressions hold** on a trace whose root output words hold
their values `V`, whose packed inputs and root outputs hold `packVals` and `rootVals`, and whose
counter constants hold their values. -/
theorem root_complete (w V : Nat → BitVec 64) (cb pb n : Nat) (ol : OutLoc)
    (hloc : ∀ k ∈ outLocs ol, w k = V k)
    (hpack : ∀ q, q < 13 → w (pb + q) = packVals V ol q)
    (hroot : ∀ r, r < 256 → w (n + r) = rootVals V ol r)
    (hctr : ∀ t, t < 32 → w (cb + t) = BitVec.ofNat 64 t) :
    (∀ r ∈ packRows ol pb, r.Sat w) ∧ ∀ x ∈ rootP cb pb n, PInstSat w x := by
  have cvm : ∀ i : Fin 8, w (ol.cv i) = V (ol.cv i) := fun i =>
    hloc _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  have msm : ∀ i : Fin 16, w (ol.msg i) = V (ol.msg i) := fun i =>
    hloc _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [packRows, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with (⟨k, rfl⟩ | ⟨k, rfl⟩) | rfl
    · refine packRow_complete ?_
      rw [hpack k.val (by omega), packVals, dif_pos k.isLt, cvm, cvm]
    · refine packRow_complete ?_
      rw [show pb + 4 + k.val = pb + (4 + k.val) by omega, hpack _ (by omega), packVals,
        dif_neg (by omega), dif_pos (by omega), msm, msm]
      simp only [Nat.add_sub_cancel_left]
    · rw [eqLin_sat_iff, PanZk.Passkey.Sha256Slab.wd, eval_word, eval_const, hpack 12 (by decide), packVals,
        dif_neg (by decide), dif_neg (by decide)]
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have ht := List.mem_range.1 ht
    have hin : (pinst (fun k => pb + k.val) (fun k => pb + 4 + k.val) (cb + t) (pb + 12) (n + 8 * t)).1.map w =
        rootIn V ol t := by
      simp only [pinst, rootIn, List.map_append, List.map_ofFn, List.map_cons, List.map_nil]
      rw [hctr t ht, hpack 12 (by decide)]
      congr 1
      apply List.ext_getElem (by simp)
      intro k h1 h2
      have hk : k < 12 := by simpa using h2
      simp only [List.length_append, List.length_ofFn] at h1
      rw [List.getElem_map, List.getElem_range]
      by_cases k4 : k < 4
      · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
        exact hpack k (by omega)
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        simp only [Function.comp_apply, List.length_ofFn]
        rw [show pb + 4 + (k - 4) = pb + k by omega]
        exact hpack k (by omega)
    refine pinstSat_of w _ ?_
    rw [hin]
    have hl : (packList (PanZk.Solana.Blake3Arx.prog.eval (unpackList (rootIn V ol t)))).length = 8 :=
      packList_length8 _ (by simp [Dsig.Compiler.Arx.Prog.eval, PanZk.Solana.Blake3Arx.prog])
    apply List.ext_getElem (by simp [pinst, hl])
    intro j h1 h2
    have hj : j < 8 := by simpa [pinst] using h1
    simp only [pinst, List.getElem_map, List.getElem_range]
    rw [Nat.add_assoc, hroot _ (by omega), rootVals, show (8 * t + j) / 8 = t by omega,
      show (8 * t + j) % 8 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      Option.getD_some]

/-! ## The compressions of one image -/

/-- What the compressions of an image read outside the words they write: the constants, the
image words and the chunk counters, in their low 32 bits. -/
structure TermBase (len : Nat) (w : Nat → BitVec 64) (cb b : Nat) (img : List UInt8) : Prop where
  consts : Consts w cb
  image : ∀ j, 4 * j < len → u (w (imageBase b + j)) = leWord img j
  ctr : ∀ t, t < chunkCount len → u (w (xconstBase len b + t)) = UInt32.ofNat t

/-- **The compressions of every image can be filled in, and its root output names only words they
write or read from the base.** There are values of the words the chunk tree writes (from
`levelBase` to `accBase`) under which every compression of `termInsts` holds, on every trace
holding the image, the constants (at a base `cb` before the term) and the chunk counters; and every
word the root output names is a constant, an image word, a counter or one of those. Who discharges
it: the run order of `termInsts` (`ArxFill.TreeOrder`), checked for every shape a node keys by
`ArxFill.treeOrderB`; the `#guard` beside `LatticeSlab.readsWritten` checks it on thirteen lengths. -/
def TreeFill : Prop :=
  ∃ fill : Nat → Nat → Nat → List UInt8 → Nat → BitVec 64,
    ∀ (len cb b : Nat) (img : List UInt8), 0 < len → len ≤ 2 ^ 32 → img.length = len →
      cb + constWords ≤ b →
      (∀ w : Nat → BitVec 64, TermBase len w cb b img →
        (∀ k, levelBase len b ≤ k → k < accBase len b → w k = fill len cb b img k) →
        ∀ x ∈ termInsts len cb b, InstSat w x) ∧
      ∀ k ∈ outLocs (termOut len cb b), InBase len cb b k ∨ (levelBase len b ≤ k ∧ k < accBase len b)

#assert_std_axioms imageOf_of maskRows_complete root_complete

end PanZk.Solana.TermComplete
