import PanZk.Solana.TermComplete
import PanZk.Solana.BankHashComplete

/-!
# The words of one bank step, and the rows they satisfy

`BankStep.stepCircuit s` places, from `changesBase`, one region per change of the shape `s`: the
lattice term of each present image, the address bytes, five words checking each present image
(`liveRows`), a carry word for two images of one length (`diffRows`) and a borrow chain to the
next change's address (`orderRows`). This module gives each region its values as functions of the
change's images and address (`termVal`, `liveVal`, `diffVal`, `bor`, `changeVal`, `stepVal`) and
proves that a trace holding them satisfies the region's rows and compressions.

The values of the tree's compression outputs are `TreeFill`'s; the packed root words, the
accumulation's carries and sums (`LatticePack.laneCarry`, `laneSum`) and every other word are
functions of those, the images, the address bytes and the accumulator words entering the change.
-/

namespace PanZk.Solana.StepComplete

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabCall (carryWord)
open PanZk.Passkey.Sha256Slab (u u_ofNat wd)
open PanZk.Solana.LatticeSlab
open PanZk.Solana.Blake3 (iv)
open PanZk.Solana.Blake3Arx (InstSat)
open PanZk.Solana.ShaComplete (carryRow_complete ofU u_ofU)
open PanZk.Solana.TermComplete

set_option autoImplicit false

abbrev Bytes := List UInt8

/-! ## One term -/

open PanZk.Solana.LatticePack (laneCarry laneSum laneMask accWord laneBlock_complete PInstSat)

theorem term_layout (len b : Nat) :
    imageBase b = b ∧ packBase len b = b + len / 4 + 2 ∧ rootBase len b = packBase len b + 13 ∧
      levelBase len b = rootBase len b + 256 ∧ levelBase len b ≤ accBase len b ∧
      xconstBase len b = accBase len b + 768 ∧ b + termWords len = xconstBase len b + chunkCount len := by
  simp only [imageBase, packBase, rootBase, levelBase, chunkBase, accBase, xconstBase, termWords,
    imageWords, compWords]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | omega | trivial

/-- The constant words at `cb` hold the constants. -/
structure ConstVals (w : Nat → BitVec 64) (cb : Nat) : Prop where
  small : ∀ v, v < constCount → w (cb + v) = BitVec.ofNat 64 v
  ivw : ∀ k, k < 8 → w (cb + constCount + k) = BitVec.ofNat 64 (iv[k]!).toNat

theorem ConstVals.consts {w : Nat → BitVec 64} {cb : Nat} (h : ConstVals w cb) : Consts w cb :=
  ⟨fun v hv => by rw [h.small v hv, u_ofNat],
    fun k => by
      rw [h.ivw k.val k.isLt, u_ofNat, UInt32.ofNat_toNat, getElem!_pos iv k.val k.isLt]
      rfl⟩

/-- The values of the words a term's root output names. -/
def termV (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (cb b : Nat) (img : Bytes) : Nat → BitVec 64 :=
  locVal (fill img.length cb b img) img.length cb b img

/-- Root output word `r` of the term. -/
def rootW (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (cb b : Nat) (img : Bytes) (r : Nat) : BitVec 64 :=
  rootVals (termV fill cb b img) (termOut img.length cb b) r

/-- The words of the term of the image `img` from `b` (constants at `cb`), added (`add`) to or
subtracted from the accumulator words `av`; the tree's words from `fill`. -/
def termVal (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (cb b : Nat) (img : Bytes) (add : Bool)
    (av : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  if k ≤ imageBase b + img.length / 4 then ofU (leWord img (k - imageBase b))
  else if k < packBase img.length b then ofU (leWord img (img.length / 4))
  else if k < rootBase img.length b then
    packVals (termV fill cb b img) (termOut img.length cb b) (k - packBase img.length b)
  else if k < levelBase img.length b then rootW fill cb b img (k - rootBase img.length b)
  else if k < accBase img.length b then fill img.length cb b img k
  else if k < accBase img.length b + 256 then
    laneCarry add (av (k - accBase img.length b)) (rootW fill cb b img (k - accBase img.length b))
  else if k < accBase img.length b + 512 then
    laneCarry add (av (k - accBase img.length b - 256)) (rootW fill cb b img (k - accBase img.length b - 256))
      &&& laneMask
  else if k < xconstBase img.length b then
    laneSum add (av (k - accBase img.length b - 512)) (rootW fill cb b img (k - accBase img.length b - 512))
  else BitVec.ofNat 64 (k - xconstBase img.length b)

/-- The accumulator words after the term. -/
def termAfter (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (cb b : Nat) (img : Bytes) (add : Bool)
    (av : Nat → BitVec 64) : Nat → BitVec 64 := fun r => laneSum add (av r) (rootW fill cb b img r)

/-- **A trace holding a term's values satisfies it**, for tree values `fill` under which the
term's tree compressions hold (`hI`) and a root output naming only base or tree words (`hloc`). -/
theorem term_of_val_at (fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64) (cb b : Nat) (img : Bytes)
    (add : Bool) (A : Nat × Nat) (av : Nat → BitVec 64) (w : Nat → BitVec 64) (hcb : cb + constWords ≤ b)
    (hI : ∀ w : Nat → BitVec 64, TermBase img.length w cb b img →
      (∀ k, levelBase img.length b ≤ k → k < accBase img.length b → w k = fill img.length cb b img k) →
      ∀ x ∈ termInsts img.length cb b, InstSat w x)
    (hloc : ∀ k ∈ outLocs (termOut img.length cb b),
      InBase img.length cb b k ∨ (levelBase img.length b ≤ k ∧ k < accBase img.length b))
    (hc : ConstVals w cb)
    (hv : ∀ k, b ≤ k → k < b + termWords img.length → w k = termVal fill cb b img add av k)
    (hA : ∀ r, r < 256 → w (accWord A r) = av r) :
      (∀ r ∈ termFixed img.length cb b, r.Sat w) ∧
      (∀ r ∈ (termBlock img.length add A b).unrollAnd, r.Sat w) ∧
      (∀ x ∈ termInsts img.length cb b, InstSat w x) ∧
      (∀ x ∈ termRootInsts img.length cb b, PInstSat w x) ∧
      (∀ r, r < 256 → w (accWord (sumAcc img.length b) r) = termAfter fill cb b img add av r) ∧
      imageOf w (imageBase b) img.length = img ∧
      ∀ j, j ≤ img.length / 4 → w (imageBase b + j) = ofU (leWord img j) := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6⟩ := term_layout img.length b
  have cc : constCount = 80 := rfl
  have cw : constWords = 88 := rfl
  have image : ∀ j, j ≤ img.length / 4 → w (imageBase b + j) = ofU (leWord img j) := fun j hj => by
    rw [hv _ (by omega) (by omega), termVal, if_pos (by omega), Nat.add_sub_cancel_left]
  have last : w (imageBase b + img.length / 4 + 1) = ofU (leWord img (img.length / 4)) := by
    rw [hv _ (by omega) (by omega), termVal, if_neg (by omega), if_pos (by omega)]
  have ctr : ∀ t, t < chunkCount img.length → w (xconstBase img.length b + t) = BitVec.ofNat 64 t := fun t ht => by
    rw [hv _ (by omega) (by omega), termVal]
    simp only [show ¬ (xconstBase img.length b + t ≤ imageBase b + img.length / 4) by omega,
      show ¬ (xconstBase img.length b + t < packBase img.length b) by omega,
      show ¬ (xconstBase img.length b + t < rootBase img.length b) by omega,
      show ¬ (xconstBase img.length b + t < levelBase img.length b) by omega,
      show ¬ (xconstBase img.length b + t < accBase img.length b) by omega,
      show ¬ (xconstBase img.length b + t < accBase img.length b + 256) by omega,
      show ¬ (xconstBase img.length b + t < accBase img.length b + 512) by omega,
      show ¬ (xconstBase img.length b + t < xconstBase img.length b) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  have tree : ∀ k, levelBase img.length b ≤ k → k < accBase img.length b → w k = fill img.length cb b img k :=
    fun k h1 h2 => by
      rw [hv _ (by omega) (by omega), termVal]
      simp only [show ¬ (k ≤ imageBase b + img.length / 4) by omega, show ¬ (k < packBase img.length b) by omega,
        show ¬ (k < rootBase img.length b) by omega, show ¬ (k < levelBase img.length b) by omega, h2, ↓reduceIte]
  have base : TermBase img.length w cb b img :=
    ⟨hc.consts, fun j hj => by rw [image j (by omega), u_ofU], fun t ht => by rw [ctr t ht, u_ofNat]⟩
  have insts := hI w base tree
  -- the words the root output names
  have locs : ∀ k ∈ outLocs (termOut img.length cb b), w k = termV fill cb b img k := by
    intro k hk
    simp only [termV, locVal]
    rcases hloc k hk with (c | c | c) | c
    · rw [if_neg (by omega), baseVal]
      by_cases s : k < cb + constCount
      · rw [if_pos ⟨c.1, s⟩]
        have := hc.small (k - cb) (by omega)
        rwa [show cb + (k - cb) = k by omega] at this
      · rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
        have := hc.ivw (k - (cb + constCount)) (by omega)
        rwa [show cb + constCount + (k - (cb + constCount)) = k by omega] at this
    · rw [if_neg (by omega), baseVal, if_neg (by omega), if_neg (by omega), if_pos c]
      have := image (k - imageBase b) (by omega)
      rwa [Nat.add_sub_cancel' c.1] at this
    · rw [if_neg (by omega), baseVal, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have := ctr (k - xconstBase img.length b) (by omega)
      rwa [Nat.add_sub_cancel' c.1] at this
    · rw [if_pos c]; exact tree k c.1 c.2
  have pack : ∀ q, q < 13 → w (packBase img.length b + q) =
      packVals (termV fill cb b img) (termOut img.length cb b) q := fun q hq => by
    rw [hv _ (by omega) (by omega), termVal, if_neg (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left]
  have root : ∀ r, r < 256 → w (rootBase img.length b + r) = rootW fill cb b img r := fun r hr => by
    rw [hv _ (by omega) (by omega), termVal, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), Nat.add_sub_cancel_left]
  have rc := root_complete w (termV fill cb b img) cb (packBase img.length b) (rootBase img.length b)
    (termOut img.length cb b) locs pack root (fun t ht => hc.small t (by omega))
  have acc : ∀ r, r < 256 →
      w (accBase img.length b + r) = laneCarry add (av r) (rootW fill cb b img r) ∧
      w (accBase img.length b + 256 + r) = w (accBase img.length b + r) &&& laneMask ∧
      w (accBase img.length b + 512 + r) = laneSum add (av r) (rootW fill cb b img r) := fun r hr => by
    have e0 : w (accBase img.length b + r) = laneCarry add (av r) (rootW fill cb b img r) := by
      rw [hv _ (by omega) (by omega), termVal]
      simp only [show ¬ (accBase img.length b + r ≤ imageBase b + img.length / 4) by omega,
        show ¬ (accBase img.length b + r < packBase img.length b) by omega,
        show ¬ (accBase img.length b + r < rootBase img.length b) by omega,
        show ¬ (accBase img.length b + r < levelBase img.length b) by omega,
        show ¬ (accBase img.length b + r < accBase img.length b) by omega,
        show accBase img.length b + r < accBase img.length b + 256 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
    refine ⟨e0, ?_, ?_⟩
    · rw [e0, hv _ (by omega) (by omega), termVal]
      simp only [show ¬ (accBase img.length b + 256 + r ≤ imageBase b + img.length / 4) by omega,
        show ¬ (accBase img.length b + 256 + r < packBase img.length b) by omega,
        show ¬ (accBase img.length b + 256 + r < rootBase img.length b) by omega,
        show ¬ (accBase img.length b + 256 + r < levelBase img.length b) by omega,
        show ¬ (accBase img.length b + 256 + r < accBase img.length b) by omega,
        show ¬ (accBase img.length b + 256 + r < accBase img.length b + 256) by omega,
        show accBase img.length b + 256 + r < accBase img.length b + 512 by omega, ↓reduceIte,
        show accBase img.length b + 256 + r - accBase img.length b - 256 = r by omega]
    · rw [hv _ (by omega) (by omega), termVal]
      simp only [show ¬ (accBase img.length b + 512 + r ≤ imageBase b + img.length / 4) by omega,
        show ¬ (accBase img.length b + 512 + r < packBase img.length b) by omega,
        show ¬ (accBase img.length b + 512 + r < rootBase img.length b) by omega,
        show ¬ (accBase img.length b + 512 + r < levelBase img.length b) by omega,
        show ¬ (accBase img.length b + 512 + r < accBase img.length b) by omega,
        show ¬ (accBase img.length b + 512 + r < accBase img.length b + 256) by omega,
        show ¬ (accBase img.length b + 512 + r < accBase img.length b + 512) by omega,
        show accBase img.length b + 512 + r < xconstBase img.length b by omega, ↓reduceIte,
        show accBase img.length b + 512 + r - accBase img.length b - 512 = r by omega]
  have hB := laneBlock_complete add A (rootBase img.length b) (accBase img.length b) w fun r hr => by
    rw [hA r hr, root r hr]; exact acc r hr
  have hF : ∀ r ∈ termFixed img.length cb b, r.Sat w := by
    intro r hr
    simp only [termFixed, List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · exact maskRows_complete (imageBase b) img w (image _ (Nat.le_refl _)) last r hr
    · exact xconstRows_complete _ _ w ctr r hr
    · exact rc.1 r hr
  refine ⟨hF, hB, insts, rc.2, fun r hr => ?_, imageOf_of w _ img fun j hj => by rw [image j (by omega), u_ofU],
    image⟩
  simp only [sumAcc, PanZk.Solana.LatticePack.laneSumAcc, accWord, Nat.one_mul]
  exact (acc r hr).2.2

/-- **A trace holding a term's values satisfies it**, with `TreeFill`'s tree values. -/
theorem term_of_val (htree : TreeFill) : ∃ fill : Nat → Nat → Nat → Bytes → Nat → BitVec 64,
    ∀ (cb b : Nat) (img : Bytes) (add : Bool) (A : Nat × Nat) (av : Nat → BitVec 64)
      (w : Nat → BitVec 64), 0 < img.length → img.length ≤ 2 ^ 32 → cb + constWords ≤ b → ConstVals w cb →
      (∀ k, b ≤ k → k < b + termWords img.length → w k = termVal fill cb b img add av k) →
      (∀ r, r < 256 → w (accWord A r) = av r) →
      (∀ r ∈ termFixed img.length cb b, r.Sat w) ∧
      (∀ r ∈ (termBlock img.length add A b).unrollAnd, r.Sat w) ∧
      (∀ x ∈ termInsts img.length cb b, InstSat w x) ∧
      (∀ x ∈ termRootInsts img.length cb b, PInstSat w x) ∧
      (∀ r, r < 256 → w (accWord (sumAcc img.length b) r) = termAfter fill cb b img add av r) ∧
      imageOf w (imageBase b) img.length = img ∧
      ∀ j, j ≤ img.length / 4 → w (imageBase b + j) = ofU (leWord img j) := by
  obtain ⟨fill, hfill⟩ := htree
  exact ⟨fill, fun cb b img add A av w hl hl' hcb hc hv hA =>
    term_of_val_at fill cb b img add A av w hcb (hfill img.length cb b img hl hl' rfl hcb).1
      (hfill img.length cb b img hl hl' rfl hcb).2 hc hv hA⟩

/-! ## The checks of one change -/

open PanZk.Solana.BankStep

theorem imgByte_of (w : Nat → BitVec 64) (ib : Nat) (img : Bytes) (p : Nat)
    (h : ∀ j, j ≤ img.length / 4 → w (ib + j) = ofU (leWord img j)) (hp : p < img.length) :
    imgByte w ib p = (img.getD p 0).toNat := by
  rw [imgByte, h _ (by omega), u_ofU, leWord_byte _ _ _ (Nat.mod_lt _ (by decide)),
    show 4 * (p / 4) + p % 4 = p by omega]

/-- A byte row holds on its byte. -/
theorem byteRow_complete (w : Nat → BitVec 64) (ib p t : Nat) (h : (w t).toNat = imgByte w ib p) :
    (byteRow ib p t).Sat w := by
  show ((byteLin ib p).eval w &&& (SlabLin.const 255#64).eval w) ^^^ (SlabLin.word t).eval w = 0#64
  rw [eval_const, eval_word, BitVec.xor_eq_zero_iff]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (255#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    byteLin_eval, h]

/-- The five check words of a live image: its executable byte, its two lamport words masked to
32 bits, the carries of their sum, and the carries of that sum plus all ones. -/
def liveVal (img : Bytes) (j : Nat) : BitVec 64 :=
  let lo := ofU (leWord img 0) &&& 0xffffffff#64
  let hi := ofU (leWord img 1) &&& 0xffffffff#64
  let c := carryWord lo hi false
  match j with
  | 0 => BitVec.ofNat 64 (img.getD (img.length - 65) 0).toNat
  | 1 => lo
  | 2 => hi
  | 3 => c
  | _ => carryWord (lo ^^^ hi ^^^ (c <<< 1)) (BitVec.allOnes 64) false

theorem mask32 (x : UInt32) : (ofU x &&& 0xffffffff#64).toNat = x.toNat := by
  rw [BitVec.toNat_and, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    ofU, BitVec.toNat_ofNat]
  have := x.toNat_lt
  omega

/-- **A live image's checks hold.** -/
theorem live_complete (w : Nat → BitVec 64) (f b : Nat) (img : Bytes) (hlive : Live img)
    (himg : ∀ j, j ≤ img.length / 4 → w (imageBase b + j) = ofU (leWord img j))
    (hf : ∀ j, j < 5 → w (f + j) = liveVal img j) :
    ∀ r ∈ liveRows (f, img.length, b), r.Sat w := by
  have l73 := hlive.len.1
  have f0 := hf 0 (by decide)
  have f1 := hf 1 (by decide)
  have f2 := hf 2 (by decide)
  have f3 := hf 3 (by decide)
  have f4 := hf 4 (by decide)
  simp only [Nat.add_zero] at f0
  have w0 := himg 0 (by omega)
  have w1 := himg 1 (by omega)
  simp only [Nat.add_zero] at w0
  have flag : (img.getD (img.length - 65) 0).toNat ≤ 1 := by
    rcases hlive.flag with e | e <;>
      simp [List.getD_eq_getElem?_getD, e]
  have r5 : (PanZk.Passkey.Sha256Slab.addRow (wd (f + 1)) (wd (f + 2)) (f + 3)).Sat w :=
    carryRow_complete (fun i hi => by rw [eval_zero]; exact zero_bits i hi)
      (by rw [eval_word, eval_word, eval_zero, f1, f2, f3]; rfl)
  have r6 : (carryRow (PanZk.Passkey.Sha256Slab.sumLin (wd (f + 1)) (wd (f + 2)) (f + 3))
      (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero (f + 4)).Sat w :=
    carryRow_complete (fun i hi => by rw [eval_zero]; exact zero_bits i hi)
      (by
        rw [f4, eval_const, eval_zero]
        simp only [PanZk.Passkey.Sha256Slab.sumLin, eval_xor, eval_word, eval_sl1, f1, f2, f3]
        rfl)
  simp only [liveRows, List.mem_cons, List.mem_nil_iff, or_false]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · refine byteRow_complete w _ _ _ ?_
    rw [imgByte_of w _ img _ himg (by omega), f0]
    simp only [liveVal]
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := (img.getD (img.length - 65) 0).toNat_lt; omega)
  · rw [eqLin_sat_iff, eval_shift, eval_srl _ _ (by decide), eval_zero, f0]
    simp only [liveVal]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    simp only [show (1 : UInt8).toNat = 1 from rfl, Nat.pow_one]
    have := (img.getD (img.length - 65) 0).toNat_lt
    rw [Nat.mod_eq_of_lt (by omega)]
    show _ = 0
    omega
  · simp only [SlabAndRow.Sat, wd, eval_word, eval_const]
    rw [w0, f1]; exact BitVec.xor_self
  · simp only [SlabAndRow.Sat, wd, eval_word, eval_const]
    rw [w1, f2]; exact BitVec.xor_self
  · exact r5
  · exact r6
  · rw [eqLin_sat_iff, eval_sr63, eval_const]
    have s := PanZk.Passkey.Sha256Slab.addRow_sum r5
    have c := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) r6).1
    rw [s] at c
    simp only [eval_word, eval_const, eval_zero, BitVec.getLsbD_zero, Bool.toNat_false, Nat.add_zero,
      BitVec.toNat_allOnes, BitVec.toNat_add, f1, f2] at c
    have v1 : (liveVal img 1).toNat = (leWord img 0).toNat := mask32 _
    have v2 : (liveVal img 2).toNat = (leWord img 1).toNat := mask32 _
    rw [v1, v2] at c
    have lam := hlive.lamports
    have e := imageOf_of w (imageBase b) img fun j hj => by rw [himg j (by omega), u_ofU]
    rw [← e, lamportsOf_image w _ _ (by omega), w0, w1, u_ofU, u_ofU] at lam
    have := (leWord img 0).toNat_lt
    have := (leWord img 1).toNat_lt
    apply BitVec.eq_of_toNat_eq
    rw [c, if_pos (by omega)]
    rfl

/-! ## Two images of one length -/

/-- The first byte where two byte strings differ. -/
def diffAt (x y : Bytes) : Nat := ((List.range x.length).find? fun i => x.getD i 0 != y.getD i 0).getD 0

theorem diffAt_spec (x y : Bytes) (hl : x.length = y.length) (ne : x ≠ y) :
    diffAt x y < x.length ∧ x.getD (diffAt x y) 0 ≠ y.getD (diffAt x y) 0 := by
  unfold diffAt
  cases e : (List.range x.length).find? fun i => x.getD i 0 != y.getD i 0 with
  | none =>
    exfalso
    apply ne
    apply List.ext_getElem hl
    intro i h1 h2
    have := List.find?_eq_none.1 e i (List.mem_range.2 h1)
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this
  | some i =>
    have p := List.find?_some e
    have m := List.mem_range.1 (List.mem_of_find?_eq_some e)
    simp only [bne_iff_ne, ne_eq] at p
    exact ⟨m, p⟩

theorem leWord_ne (x y : Bytes) (i : Nat) (h : x.getD i 0 ≠ y.getD i 0) :
    leWord x (i / 4) ≠ leWord y (i / 4) := by
  intro e
  apply h
  have a := leWord_byte x (i / 4) (i % 4) (Nat.mod_lt _ (by decide))
  have b := leWord_byte y (i / 4) (i % 4) (Nat.mod_lt _ (by decide))
  rw [e, b, show 4 * (i / 4) + i % 4 = i by omega] at a
  exact UInt8.toNat_inj.1 a.symm

/-- The carry word of two differing images' word: the carries of its two low halves' sum with
all ones, which overflows exactly when they differ. -/
def diffVal (x y : Bytes) (d : Nat) : BitVec 64 :=
  carryWord ((ofU (leWord x d) <<< 32) ^^^ (ofU (leWord y d) <<< 32)) (BitVec.allOnes 64) false

theorem diff_complete (w : Nat → BitVec 64) (ib ib' d c : Nat) (x y : Bytes)
    (hx : w (ib + d) = ofU (leWord x d)) (hy : w (ib' + d) = ofU (leWord y d))
    (ne : leWord x d ≠ leWord y d) (hc : w c = diffVal x y d) :
    ∀ r ∈ [carryRow ((SlabLin.shift (ib + d) (.sll 32)).xor (SlabLin.shift (ib' + d) (.sll 32)))
        (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c,
      SlabAndRow.eqLin (sr63 c) (SlabLin.const 1#64)], r.Sat w := by
  have ev : ((SlabLin.shift (ib + d) (.sll 32)).xor (SlabLin.shift (ib' + d) (.sll 32))).eval w =
      (ofU (leWord x d) <<< 32) ^^^ (ofU (leWord y d) <<< 32) := by
    rw [eval_xor, eval_shift, eval_shift, eval_sll _ _ (by decide), eval_sll _ _ (by decide), hx, hy]
    rfl
  have r1 : (carryRow ((SlabLin.shift (ib + d) (.sll 32)).xor (SlabLin.shift (ib' + d) (.sll 32)))
      (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c).Sat w :=
    carryRow_complete (fun i hi => by rw [eval_zero]; exact zero_bits i hi)
      (by rw [ev, eval_const, eval_zero, hc]; rfl)
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro r (rfl | rfl)
  · exact r1
  · rw [eqLin_sat_iff, eval_sr63, eval_const]
    have s := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) r1).1
    rw [ev, eval_const, eval_zero] at s
    simp only [BitVec.getLsbD_zero, Bool.toNat_false, Nat.add_zero, BitVec.toNat_allOnes] at s
    have a := (leWord x d).toNat_lt
    have b := (leWord y d).toNat_lt
    have nz : 0 < ((ofU (leWord x d) <<< 32) ^^^ (ofU (leWord y d) <<< 32)).toNat := by
      apply Nat.pos_of_ne_zero
      intro z
      have z' : (ofU (leWord x d) <<< 32) ^^^ (ofU (leWord y d) <<< 32) = 0#64 :=
        BitVec.eq_of_toNat_eq (by rw [z]; rfl)
      rw [BitVec.xor_eq_zero_iff] at z'
      have := congrArg BitVec.toNat z'
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, ofU, ofU,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (leWord x d).toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (leWord y d).toNat < 2 ^ 64)] at this
      exact ne (UInt32.toNat_inj.1 (by omega))
    apply BitVec.eq_of_toNat_eq
    rw [s, if_pos (by omega)]
    rfl

/-! ## The address order -/

/-- The borrow chain's carry word `k` for the digits `x k`, `y k` (`k < n`, most significant
first): the carries of `y k + ¬ x k` plus the top bit of the next digit's carry word. -/
def bor (x y : Nat → BitVec 64) (n k : Nat) : BitVec 64 :=
  if k + 1 < n then carryWord (y k) (~~~ x k) ((bor x y n (k + 1)).getLsbD 63)
  else carryWord (y k) (~~~ x k) false
termination_by n - k

theorem ltRows_complete (w : Nat → BitVec 64) : ∀ (ds : List (SlabLin × SlabLin)) (c : Nat),
    (∀ k (hk : k < ds.length), w (c + k) = carryWord ((ds[k]'hk).2.eval w) (~~~ (ds[k]'hk).1.eval w)
      (if k + 1 < ds.length then (w (c + k + 1)).getLsbD 63 else false)) →
    ∀ r ∈ ltRows ds c, r.Sat w
  | [], _, _ => fun _ hr => by simp [ltRows] at hr
  | [(x, y)], c, h => by
    intro r hr
    simp only [ltRows, List.mem_singleton] at hr
    subst hr
    refine carryRow_complete (fun i hi => by rw [eval_zero]; exact zero_bits i hi) ?_
    have := h 0 (by simp)
    simp only [Nat.add_zero, List.length_singleton, Nat.lt_irrefl, ↓reduceIte] at this
    rw [this, eval_not, eval_zero]
    rfl
  | (x, y) :: d :: ds, c, h => by
    intro r hr
    simp only [ltRows, List.mem_cons] at hr
    rcases hr with rfl | hr
    · refine carryRow_complete (sr63_bits w (c + 1)) ?_
      have := h 0 (by simp)
      simp only [Nat.add_zero, List.length_cons, show 0 + 1 < ds.length + 1 + 1 by omega, ↓reduceIte,
        List.getElem_cons_zero] at this
      rw [this, eval_not, eval_sr63, BitVec.getLsbD_ushiftRight]
    · refine ltRows_complete w (d :: ds) (c + 1) (fun k hk => ?_) r (by simpa [ltRows] using hr)
      have := h (k + 1) (by simp at hk ⊢; omega)
      simp only [List.length_cons, List.getElem_cons_succ] at this hk ⊢
      rw [show c + 1 + k = c + (k + 1) by omega, this,
        show c + (k + 1) + 1 = c + 1 + k + 1 by omega]
      congr 2
      simp only [show (k + 1 + 1 < ds.length + 1 + 1) = (k + 1 < ds.length + 1) by
        apply propext; omega]

/-- Digit strings of equal length below the base compare as numbers the way they compare
lexicographically: the converse of `BankStep.lex_of_D_lt`. -/
theorem D_lt_of_lex : ∀ (xs ys : List UInt8), xs.length = ys.length → xs < ys →
    D (xs.map UInt8.toNat) < D (ys.map UInt8.toNat)
  | [], [], _, h => absurd h (List.lt_irrefl _)
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len
  | x :: xs, y :: ys, len, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at len
    have bx := D_lt (xs.map UInt8.toNat) (by simp; intro b _; have := b.toNat_lt; omega)
    have by' := D_lt (ys.map UInt8.toNat) (by simp; intro b _; have := b.toNat_lt; omega)
    simp only [List.length_map] at bx by'
    rw [← len] at by'
    simp only [List.map_cons, D_cons, List.length_map]
    rw [← len, num_lt_iff bx by']
    cases h with
    | cons h => exact .inr ⟨rfl, D_lt_of_lex xs ys len h⟩
    | rel h => exact .inl h

/-- The address bytes as the trace holds them. -/
def keyVal (key : Bytes) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (key.getD i 0).toNat

/-- **The order rows hold** when the borrow chain's words are `bor` of the two addresses. -/
theorem order_complete (w : Nat → BitVec 64) (p q : Placed) (kp kq : Bytes) (lp : kp.length = 32)
    (lq : kq.length = 32) (lt : kp < kq) (hp : ∀ i, i < 32 → w (p.sb + i) = keyVal kp i)
    (hq : ∀ i, i < 32 → w (q.sb + i) = keyVal kq i)
    (hb : ∀ k, k < 32 → w (p.ob + k) = bor (keyVal kp) (keyVal kq) 32 k) :
    ∀ r ∈ orderRows p q, r.Sat w := by
  have rows : ∀ r ∈ ltRows ((List.range 32).map fun i => (wd (p.sb + i), wd (q.sb + i))) p.ob, r.Sat w := by
    refine ltRows_complete w _ _ fun k hk => ?_
    have hk : k < 32 := by simpa using hk
    simp only [List.getElem_map, List.getElem_range, eval_word, List.length_map, List.length_range]
    rw [hb k hk, hp k hk, hq k hk, bor]
    by_cases e : k + 1 < 32
    · rw [if_pos e, if_pos e, show p.ob + k + 1 = p.ob + (k + 1) by omega, hb (k + 1) e]
    · rw [if_neg e, if_neg e]
  intro r hr
  simp only [orderRows, List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | rfl
  · exact rows r hr
  · have s := ltRows_sound w _ p.ob (by simp) rows
    rw [eqLin_sat_iff, eval_sr63, eval_const]
    have key : ∀ (k : Bytes), k.length = 32 → ∀ (f : Nat → Nat), (∀ i, i < 32 → f i = (k.getD i 0).toNat) →
        ((List.range 32).map f) = k.map UInt8.toNat := by
      intro k hk f hf
      apply List.ext_getElem (by simp [hk])
      intro i h1 h2
      have hi : i < k.length := by simpa using h2
      simp only [List.getElem_map, List.getElem_range]
      rw [hf i (by simpa using h1)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have ex : ((List.range 32).map fun i => (wd (p.sb + i), wd (q.sb + i))).map (fun d => (d.1.eval w).toNat) =
        kp.map UInt8.toNat := by
      rw [List.map_map]
      refine key kp lp _ fun i hi => ?_
      simp only [Function.comp_apply, eval_word, hp i hi, keyVal, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := (kp.getD i 0).toNat_lt; omega)
    have ey : ((List.range 32).map fun i => (wd (p.sb + i), wd (q.sb + i))).map (fun d => (d.2.eval w).toNat) =
        kq.map UInt8.toNat := by
      rw [List.map_map]
      refine key kq lq _ fun i hi => ?_
      simp only [Function.comp_apply, eval_word, hq i hi, keyVal, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := (kq.getD i 0).toNat_lt; omega)
    rw [ex, ey] at s
    exact BitVec.eq_of_toNat_eq (s.2 (D_lt_of_lex kp kq (lp.trans lq.symm) lt))

/-! ## The address bytes -/

theorem key_complete (w : Nat → BitVec 64) (sb bb : Nat) (img key : Bytes) (hl : 32 ≤ img.length)
    (hk : keyOf img = key)
    (himg : ∀ j, j ≤ img.length / 4 → w (imageBase bb + j) = ofU (leWord img j))
    (hs : ∀ i, i < 32 → w (sb + i) = keyVal key i) :
    ∀ i, i < 32 → (byteRow (imageBase bb) (img.length - 32 + i) (sb + i)).Sat w := by
  intro i hi
  refine byteRow_complete w _ _ _ ?_
  rw [imgByte_of w _ img _ himg (by omega), hs i hi, keyVal, BitVec.toNat_ofNat, ← hk, keyOf,
    PanZk.Passkey.Sha256Words.getD_drop]
  exact Nat.mod_eq_of_lt (by have := (img.getD (img.length - 32 + i) 0).toNat_lt; omega)

end PanZk.Solana.StepComplete
