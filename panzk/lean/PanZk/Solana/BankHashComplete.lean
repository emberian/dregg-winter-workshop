import PanZk.Solana.BankStep
import PanZk.Solana.ShaComplete
import Dsig.Tactics.StdAxioms

/-!
# Completeness of the bank hash and the parent opening

The bank step circuit hashes twice with SHA-256: the bank hash (`BankSlab.bankRows`, here as
`BankStep.bankFixed` and a byte-link block) and the opening of the parent's lattice vector
(`BankStep.openRowsAt`). Both are chains of compression instances whose message words are
pinned or linked. This module states that they hold on a trace carrying the padded message, the
compression function folded over its blocks, and, for the byte links, the bytes of the
accumulator words.

* `chain_complete`: one hashed message: the pins and the instances, for any message, any
  initial value words and any outputs carrying `iterW` of its padded words.
* `sha256_padWord`: the digest of the message is the digest of the last outputs.
* `linkBlock_complete`: the byte-link block holds when message byte `32 + q` is little-endian byte
  `q mod 8` of the vector's word `q / 8` (four coordinates a word).
* `digestBytes_inj`, `word_of_beBytes`: a digest is determined by its bytes, a word by its four.
-/

namespace PanZk.Solana.BankHashComplete

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Emit.RealCrypto (sha256Compress shaH0)
open PanZk.Passkey (sha256 digestBytes)
open PanZk.Passkey.Sha256Slab (u wd u_ofNat)
open PanZk.Passkey.Sha256Words
open PanZk.Passkey.Sha256ArxChain
open PanZk.Solana.ShaComplete
open PanZk.Solana.BankStep (linkBlock linkTemplate laneByteRow leByte leByte_bit)
open PanZk.Solana.LatticePack (accWord)

set_option autoImplicit false

/-! ## Words from bytes -/

theorem word_of_beBytes {x y : UInt32} (h : ∀ k, k < 4 → beByte x k = beByte y k) : x = y := by
  rw [← word32_beByte x, ← word32_beByte y, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide)]

theorem digestBytes_getD' (h : Vector UInt32 8) (p : Nat) (hp : p < 32) :
    (digestBytes h).getD p 0 = beByte h[p / 4]! (p % 4) := by
  rw [digestBytes_getD _ _ hp]
  simp [vget, show p / 4 < 8 by omega]

theorem digestBytes_inj {h h' : Vector UInt32 8} (e : digestBytes h = digestBytes h') : h = h' := by
  apply Vector.ext
  intro i hi
  have : h[i]! = h'[i]! := word_of_beBytes fun k hk => by
    have := congrArg (fun l => List.getD l (4 * i + k) 0) e
    simp only [digestBytes_getD' _ _ (show 4 * i + k < 32 by omega),
      show (4 * i + k) / 4 = i by omega, show (4 * i + k) % 4 = k by omega] at this
    exact this
  simpa [hi] using this

/-! ## One hashed message -/

theorem iterW_congr : ∀ (k : Nat) (f g : Nat → UInt32) (H : Vector UInt32 8),
    (∀ j, j < 16 * k → f j = g j) → iterW f k H = iterW g k H
  | 0, _, _, _, _ => rfl
  | k + 1, f, g, H, h => by
    simp only [iterW]
    have e : (Vector.ofFn fun i : Fin 16 => f i.val) = Vector.ofFn fun i : Fin 16 => g i.val := by
      apply Vector.ext; intro i hi; simp only [Vector.getElem_ofFn]; exact h i (by omega)
    rw [e]
    exact iterW_congr k _ _ _ fun j hj => h (16 + j) (by omega)

/-- **A hashed message is satisfied.** Pins and instances hold on a trace whose initial value
words are the initial hash value, whose message words carry the padded message and whose
outputs carry the compression function folded over its blocks. -/
theorem chain_complete (w : Nat → BitVec 64) (hv mw : Nat → Nat) (ob : Nat) (m : List UInt8)
    (L n : Nat) (hiv : ∀ i, i < 8 → w (hv i) = BitVec.ofNat 64 (vget shaH0 i).toNat)
    (hmsg : ∀ j, j < 16 * n → u (w (mw j)) = padWord m L n j)
    (hout : ∀ k, k < n → ∀ i, i < 8 → u (w (ob + 8 * k + i)) = (iterW (padWord m L n) (k + 1) shaH0)[i]!) :
    (∀ r ∈ hashRows hv mw L n, r.Sat w) ∧ ∀ x ∈ chainInsts hv mw ob n, ShaSat w x := by
  refine ⟨hashRows_complete w hv mw L n hiv fun p hL hp => ?_, ?_⟩
  · rw [hmsg _ (by omega), padWord_beByte, padded, if_neg (by omega)]
  · refine chainInsts_complete w n hv mw ob shaH0 (fun i hi => ?_) fun k hk i hi => ?_
    · rw [hiv i hi, u_ofNat, UInt32.ofNat_toNat]
      simp [vget, hi]
    · rw [hout k hk i hi, iterW_congr _ _ _ _ fun j hj => (hmsg j (by omega)).symm]

/-- **The digest of a padded message.** -/
theorem sha256_padWord (m : List UInt8) (L n : Nat) (hm : m.length = L) (hn : n = (L + 8) / 64 + 1) :
    sha256 m = digestBytes (iterW (padWord m L n) n shaH0) := by
  have e := sha256_of_stream (padWord m L n) L n hn fun p hL hp => by
    rw [stream_getD _ _ p (by omega), padWord_beByte, padded, if_neg (by omega)]
  rwa [stream_padWord_take m L n hm (by omega) _ fun _ _ => rfl] at e

/-- Word `j < 8` of a message that starts with a digest is the digest's word `j`. -/
theorem padWord_digest (h : Vector UInt32 8) (rest : List UInt8) (L n j : Nat) (hj : j < 8)
    (hL : 32 ≤ L) : padWord (digestBytes h ++ rest) L n j = h[j]! := by
  apply word_of_beBytes
  intro k hk
  have := padWord_beByte (digestBytes h ++ rest) L n (4 * j + k)
  rw [show (4 * j + k) / 4 = j by omega, show (4 * j + k) % 4 = k by omega] at this
  rw [this, padded, if_pos (by omega), PanZk.Zkvm.Sha256XorAnd.getD_append_left
    (by rw [length_digestBytes]; omega), digestBytes_getD' _ _ (by omega),
    show (4 * j + k) / 4 = j by omega, show (4 * j + k) % 4 = k by omega]

/-! ## The byte links of a vector -/

/-- **A lane byte link holds on its byte.** -/
theorem laneByteRow_complete {ia ka ib kb : Nat} {w : Nat → BitVec 64} (hka : ka < 4) (hkb : kb < 8)
    (h : beByte (u (w ia)) ka = leByte (w ib) kb) : (laneByteRow ia ka ib kb).Sat w := by
  have s8 : (UInt8.ofNat (8 * kb)).toNat = 8 * kb := by rw [UInt8.toNat_ofNat']; omega
  show (((PanZk.Passkey.Sha256Slab.shr ia (8 * (3 - ka))).xor
      (SlabLin.shift ib (.srl (UInt8.ofNat (8 * kb))))).eval w &&&
    (SlabLin.const (BitVec.ofNat 64 255)).eval w) ^^^ SlabLin.zero.eval w = 0#64
  rw [eval_const, eval_zero, eval_xor, eval_shift, eval_srl _ _ (by omega), s8]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_zero,
    decide_eq_true hi, Bool.true_and, Bool.xor_false]
  by_cases h8 : i < 8
  · rw [shr_byte_bit w ia ka i hka h8, BitVec.getLsbD_ushiftRight, ← leByte_bit _ kb i h8, h]
    simp
  · rw [testBit_lt_256 255 i (by decide) (by omega)]
    simp

/-- **The byte-link block holds** when message byte `32 + q` (byte `q mod 4` of message word
`m0 + q / 4`) is little-endian byte `q mod 8` of word `q / 8` of the accumulator `A`. -/
theorem linkBlock_complete (A : Nat × Nat) (m0 : Nat) (w : Nat → BitVec 64)
    (h : ∀ q, q < 2048 → beByte (u (w (m0 + q / 4))) (q % 4) = leByte (w (accWord A (q / 8))) (q % 8)) :
    ∀ r ∈ (linkBlock A m0).unrollAnd, r.Sat w := by
  intro row hrow
  obtain ⟨ρ, hρ, hrow⟩ := List.mem_flatMap.1 hrow
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hrow
  have hρ : ρ < 256 := by simpa [linkBlock] using List.mem_range.1 hρ
  rw [Dsig.Compiler.SlabGadgets.UniformRowBlock.instAnd_sat]
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (show t ∈ linkTemplate from ht)
  have he := List.mem_range.1 he
  refine laneByteRow_complete (Nat.mod_lt _ (by decide)) he ?_
  have hq := h (8 * ρ + e) (by omega)
  rw [show (8 * ρ + e) / 8 = ρ by omega, show (8 * ρ + e) % 8 = e by omega,
    show (8 * ρ + e) % 4 = e % 4 by omega] at hq
  have v2 : (linkBlock A m0).view ρ w 2 = w (accWord A ρ) := by
    simp [UniformRowBlock.view, linkBlock, BlockRef.value, accWord, Nat.mul_comm]
  have v0 : (linkBlock A m0).view ρ w (e / 4) = w (m0 + (8 * ρ + e) / 4) := by
    rcases (by omega : e / 4 = 0 ∨ e / 4 = 1) with e4 | e4
    · rw [e4]
      simp only [UniformRowBlock.view, linkBlock, List.getElem?_cons_zero, BlockRef.value]
      congr 1; omega
    · rw [e4]
      simp only [UniformRowBlock.view, linkBlock, List.getElem?_cons_succ, List.getElem?_cons_zero,
        BlockRef.value]
      congr 1; omega
  rw [v0, v2]
  exact hq

#assert_std_axioms digestBytes_inj chain_complete sha256_padWord padWord_digest linkBlock_complete

end PanZk.Solana.BankHashComplete
