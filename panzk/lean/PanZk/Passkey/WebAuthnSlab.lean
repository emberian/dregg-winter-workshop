import PanZk.Passkey.Sha256Chain
import PanZk.Passkey.Relation

/-! # The hashing and `authenticatorData` checks of a WebAuthn assertion as a `SlabCircuit`

`webauthnSlab sh` is a `Dsig.Compiler.SlabCircuit` (AND rows only, so `SLBC` v1 bytes from
`encodeSlabCircuitSlbc`) over 32-bit values in the low halves of 64-bit words. For a public shape
`sh` (the `clientDataJSON` length and prefix, the RP ID hash, the user-verification policy and
the stored signature counter) it constrains a private `clientDataJSON` and `authenticatorData`:

* `SHA-256(clientDataJSON)` by `(cdjLen + 8) / 64 + 1` compressions (`Sha256Slab.compressRows`),
  with the padding bytes pinned;
* `e = SHA-256(authenticatorData ‖ SHA-256(clientDataJSON))` by two more, the inner digest linked
  byte for byte to positions `37 .. 68` of the outer message;
* the first bytes of `clientDataJSON` equal to the public prefix;
* `authenticatorData[0 .. 32]` equal to the RP ID hash, the flags `UP` set, `AT` and `ED` clear,
  `UV` set when required, `BS` only with `BE`, and the signature counter above the stored one.

`webauthnRows_sound` states these for the byte strings read off a satisfying trace.
`webauthn_slab_refines` is the refinement to `PanZk.Passkey.verifies`: a satisfying trace,
together with the three checks this circuit does not make (the JSON grammar of
`clientDataJSON` after its prefix, the key commitment, and P-256 ECDSA on `e`), gives an
assertion that verifies. Those three are the automaton, the key-commitment hash and the
`Circle-P256` half of `crates/panzk-passkey`.

Layout: the `clientDataJSON` chain from word `0`, the outer chain from `sh.mb`, four more words
from `sh.xb`. Each compression is a `Sha256Slab` region of 936 words whose first sixteen hold
its block.
-/

namespace PanZk.Passkey.WebAuthnSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Emit.RealCrypto (sha256Compress shaH0)
open Dsig.Emit.P256 (ecdsaP256Verify)
open PanZk.Passkey.Sha256Slab PanZk.Passkey.Sha256Words PanZk.Passkey.Sha256Chain
open PanZk.Zkvm.Sha256XorAnd (getD_append_left getD_append_right)

set_option autoImplicit false

/-! ## The assertion circuit -/

/-- The public shape of the circuit. -/
structure Shape where
  /-- Length of `clientDataJSON`. -/
  cdjLen : Nat
  /-- Public prefix of `clientDataJSON`. -/
  pfx : List UInt8
  /-- `SHA-256` of the RP ID. -/
  rpHash : List UInt8
  requireUV : Bool
  /-- The stored signature counter. -/
  stored : Nat

namespace Shape

/-- `clientDataJSON` takes `kc + 1` blocks. -/
def kc (sh : Shape) : Nat := (sh.cdjLen + 8) / 64
/-- Base of the two-block chain of `authenticatorData ‖ SHA-256(clientDataJSON)`. -/
def mb (sh : Shape) : Nat := 936 * (sh.kc + 1)
/-- Base of the four extra words. -/
def xb (sh : Shape) : Nat := 936 * (sh.kc + 3)
/-- The word holding `authenticatorData[32 .. 36]`: the flags and three counter bytes. -/
def fw (sh : Shape) : Nat := mIdx sh.mb 8

end Shape

/-- Bytes `37 .. 68` of the outer message are the digest of `clientDataJSON`. -/
def hashLinkRows (sh : Shape) : List SlabAndRow :=
  (List.range 32).map fun r =>
    linkByteRow (mIdx sh.mb ((37 + r) / 4)) ((37 + r) % 4) (oIdx (0 + 936 * sh.kc) (r / 4)) (r % 4)

/-- `clientDataJSON` starts with the public prefix. -/
def pfxRows (sh : Shape) : List SlabAndRow :=
  (List.range sh.pfx.length).map fun p => pinByteRow (mIdx 0 (p / 4)) (p % 4) (sh.pfx.getD p 0)

/-- `authenticatorData[0 .. 32]` is the RP ID hash. -/
def rpRows (sh : Shape) : List SlabAndRow :=
  (List.range 32).map fun p => pinByteRow (mIdx sh.mb (p / 4)) (p % 4) (sh.rpHash.getD p 0)

/-- Flags: `UP` set, `AT` and `ED` clear, `UV` set when required. -/
def flagRow (sh : Shape) : SlabAndRow :=
  byteMaskRow sh.fw 0 (if sh.requireUV then 0xC5 else 0xC1) (if sh.requireUV then 5 else 1)

/-- `BS` only with `BE`: word `xb` is `BS` on bit 0, and `BS ∧ ¬BE = 0` there. -/
def bsRows (sh : Shape) : List SlabAndRow :=
  [⟨shr sh.fw 28, SlabLin.const 1#64, wd sh.xb⟩,
   ⟨wd sh.xb, (shr sh.fw 27).not, SlabLin.zero⟩]

/-- A word below `2^32`. -/
def u32Row (i : Nat) : SlabAndRow := SlabAndRow.eqLin (SlabLin.shift i (.srl 32)) SlabLin.zero

/-- The counter `authenticatorData[33 .. 37]` is word `xb + 1`, which is the stored counter plus
one plus word `xb + 2`, both below `2^32` (word `xb + 3` holds the carries). -/
def cntRowsNZ (sh : Shape) : List SlabAndRow :=
  (List.range 4).map (fun r =>
    linkByteRow (sh.xb + 1) r (mIdx sh.mb ((33 + r) / 4)) ((33 + r) % 4)) ++
  [u32Row (sh.xb + 1), u32Row (sh.xb + 2),
   addRow (SlabLin.const (BitVec.ofNat 64 (sh.stored + 1))) (wd (sh.xb + 2)) (sh.xb + 3),
   SlabAndRow.eqLin (wd (sh.xb + 1))
     (sumLin (SlabLin.const (BitVec.ofNat 64 (sh.stored + 1))) (wd (sh.xb + 2)) (sh.xb + 3))]

/-- No counter rows when the stored counter is zero: every counter then passes. -/
def cntRows (sh : Shape) : List SlabAndRow := if sh.stored = 0 then [] else cntRowsNZ sh

/-- The rows of the assertion circuit. -/
def webauthnRows (sh : Shape) : List SlabAndRow :=
  hashRows 0 sh.kc sh.cdjLen ++ hashRows sh.mb 1 69 ++ hashLinkRows sh ++ pfxRows sh ++ rpRows sh ++
    [flagRow sh] ++ bsRows sh ++ cntRows sh

/-- The assertion circuit: AND rows only, no public words (the public values are constants of
the rows). -/
def webauthnSlab (sh : Shape) : SlabCircuit :=
  { numWords := sh.xb + 4, pubIoWords := [], andRows := webauthnRows sh }

/-- The `SLBC` bytes of the assertion circuit. -/
def webauthnSlbc (sh : Shape) : ByteArray := encodeSlabCircuitSlbc (webauthnSlab sh)

theorem webauthnSlab_rows {sh : Shape} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : (webauthnSlab sh).Sat pubIo w) : ∀ r ∈ webauthnRows sh, r.Sat w := by
  intro r hr
  exact h.2.2.1 r (by simpa [SlabCircuit.allAndRows, webauthnSlab] using hr)

/-! ## What a satisfying trace holds -/

/-- The `clientDataJSON` of a trace. -/
def cdjOf (sh : Shape) (w : Nat → BitVec 64) : List UInt8 :=
  (msgBytes 0 (sh.kc + 1) w).take sh.cdjLen

/-- The `authenticatorData` of a trace. -/
def adOf (sh : Shape) (w : Nat → BitVec 64) : List UInt8 := (msgBytes sh.mb 2 w).take 37

/-- The signed digest `e` of a trace, as a hash value. -/
def eVec (sh : Shape) (w : Nat → BitVec 64) : Vector UInt32 8 := outVec (sh.mb + 936 * 1) w

theorem length_cdjOf (sh : Shape) (w : Nat → BitVec 64) : (cdjOf sh w).length = sh.cdjLen := by
  rw [cdjOf, List.length_take, length_msgBytes]
  unfold Shape.kc
  omega

theorem length_adOf (sh : Shape) (w : Nat → BitVec 64) : (adOf sh w).length = 37 := by
  rw [adOf, List.length_take, length_msgBytes]
  rfl

theorem sha256_length (m : List UInt8) : (sha256 m).length = 32 := by
  rw [sha256, length_digestBytes]

theorem u_toNat (x : BitVec 64) : (u x).toNat = x.toNat % 2 ^ 32 := by
  show (x.setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth]

theorem u32Row_sound {i : Nat} {w : Nat → BitVec 64} (h : (u32Row i).Sat w) : (w i).toNat < 2 ^ 32 := by
  have hr := (eqLin_sat_iff w _ _).1 h
  rw [eval_shift, eval_srl _ _ (by decide), eval_zero] at hr
  have h32 : (32 : UInt8).toNat = 32 := rfl
  have ht := congrArg BitVec.toNat hr
  rw [h32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at ht
  have h0 : (0#64).toNat = 0 := rfl
  rw [h0] at ht
  omega

/-- The inner digest sits at bytes `37 .. 68` of the outer message. -/
theorem hashLink_sound (sh : Shape) (w : Nat → BitVec 64) (h : ∀ r ∈ hashLinkRows sh, r.Sat w)
    (r : Nat) (hr : r < 32) :
    (msgBytes sh.mb 2 w).getD (37 + r) 0 = (digestBytes (outVec (0 + 936 * sh.kc) w)).getD r 0 := by
  have hrow := linkByteRow_sound (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (h (linkByteRow (mIdx sh.mb ((37 + r) / 4)) ((37 + r) % 4) (oIdx (0 + 936 * sh.kc) (r / 4)) (r % 4))
      (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩))
  rw [msgBytes_getD _ _ _ (37 + r) (by omega), digestBytes_getD _ r hr, hrow]
  simp only [vget, show r / 4 < 8 from by omega, ↓reduceDIte, outVec, Vector.getElem_ofFn]

theorem bsRows_sound (sh : Shape) (w : Nat → BitVec 64) (h : ∀ r ∈ bsRows sh, r.Sat w)
    (h28 : (w sh.fw).getLsbD 28 = true) : (w sh.fw).getLsbD 27 = true := by
  have h1 := andRow_eq (h ⟨shr sh.fw 28, SlabLin.const 1#64, wd sh.xb⟩ (by simp [bsRows]))
  have h2 := andRow_eq (h ⟨wd sh.xb, (shr sh.fw 27).not, SlabLin.zero⟩ (by simp [bsRows]))
  rw [eval_word, shr, eval_shift, eval_const] at h1
  rw [eval_zero, eval_word, eval_not, shr, eval_shift] at h2
  have b1 := congrArg (fun x => BitVec.getLsbD x 0) h1
  have b2 := congrArg (fun x => BitVec.getLsbD x 0) h2
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at b1 b2
  rw [shrOp_bit 28 (by decide) _ 0 (by decide)] at b1
  rw [shrOp_bit 27 (by decide) _ 0 (by decide)] at b2
  simp only [Nat.add_zero] at b1 b2
  rw [h28] at b1
  revert b1 b2
  cases (w sh.xb).getLsbD 0 <;> cases (w sh.fw).getLsbD 27 <;> simp

theorem cntRows_sound (sh : Shape) (w : Nat → BitVec 64) (hne : sh.stored ≠ 0) (hst : sh.stored < 2 ^ 32)
    (h : ∀ r ∈ cntRows sh, r.Sat w) :
    (∀ r, r < 4 → beByte (u (w (sh.xb + 1))) r = (msgBytes sh.mb 2 w).getD (33 + r) 0) ∧
      sh.stored < (u (w (sh.xb + 1))).toNat := by
  have h' : ∀ r ∈ cntRowsNZ sh, r.Sat w := by
    intro r hr
    apply h r
    simp only [cntRows, hne, ↓reduceIte]
    exact hr
  constructor
  · intro r hr
    have hrow := linkByteRow_sound hr (Nat.mod_lt _ (by decide))
      (h' (linkByteRow (sh.xb + 1) r (mIdx sh.mb ((33 + r) / 4)) ((33 + r) % 4))
        (List.mem_append_left _ (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩)))
    rw [msgBytes_getD _ _ _ (33 + r) (by omega)]
    exact hrow
  · have h1 := u32Row_sound (h' (u32Row (sh.xb + 1)) (by simp [cntRowsNZ]))
    have h2 := u32Row_sound (h' (u32Row (sh.xb + 2)) (by simp [cntRowsNZ]))
    have ha := addRow_sum (h' (addRow (SlabLin.const (BitVec.ofNat 64 (sh.stored + 1))) (wd (sh.xb + 2))
      (sh.xb + 3)) (by simp [cntRowsNZ]))
    have he := (eqLin_sat_iff w _ _).1 (h' (SlabAndRow.eqLin (wd (sh.xb + 1))
      (sumLin (SlabLin.const (BitVec.ofNat 64 (sh.stored + 1))) (wd (sh.xb + 2)) (sh.xb + 3)))
      (by simp [cntRowsNZ]))
    rw [eval_word, ha, eval_const, eval_word] at he
    have ht := congrArg BitVec.toNat he
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
    rw [u_toNat]
    omega

/-! ### Flag bits -/

set_option maxRecDepth 100000 in
theorem flag_fin : ∀ n : Fin 256,
    ((UInt8.ofNat n.val &&& flagUP != 0) = (UInt8.ofNat n.val).toBitVec.getLsbD 0) ∧
    ((UInt8.ofNat n.val &&& flagUV != 0) = (UInt8.ofNat n.val).toBitVec.getLsbD 2) ∧
    ((UInt8.ofNat n.val &&& flagBE != 0) = (UInt8.ofNat n.val).toBitVec.getLsbD 3) ∧
    ((UInt8.ofNat n.val &&& flagBS != 0) = (UInt8.ofNat n.val).toBitVec.getLsbD 4) ∧
    ((UInt8.ofNat n.val &&& flagAT != 0) = (UInt8.ofNat n.val).toBitVec.getLsbD 6) ∧
    ((UInt8.ofNat n.val &&& flagED != 0) = (UInt8.ofNat n.val).toBitVec.getLsbD 7) := by
  decide

/-- Testing a flag is reading its bit. -/
theorem flag_bits (F : UInt8) :
    ((F &&& flagUP != 0) = F.toBitVec.getLsbD 0) ∧ ((F &&& flagUV != 0) = F.toBitVec.getLsbD 2) ∧
    ((F &&& flagBE != 0) = F.toBitVec.getLsbD 3) ∧ ((F &&& flagBS != 0) = F.toBitVec.getLsbD 4) ∧
    ((F &&& flagAT != 0) = F.toBitVec.getLsbD 6) ∧ ((F &&& flagED != 0) = F.toBitVec.getLsbD 7) := by
  have h := flag_fin ⟨F.toNat, F.toNat_lt⟩
  rw [show UInt8.ofNat (Fin.val (⟨F.toNat, F.toNat_lt⟩ : Fin 256)) = F from UInt8.ofNat_toNat] at h
  exact h

theorem flags_adOf (sh : Shape) (w : Nat → BitVec 64) : flags (adOf sh w) = beByte (u (w sh.fw)) 0 := by
  rw [flags, adOf, getD_take _ 37 32 (by decide), msgBytes_getD _ _ _ 32 (by decide)]
  rfl

/-- Bit `i` of the flags byte is bit `24 + i` of its word. -/
theorem flag_word (x : BitVec 64) (i : Nat) (hi : i < 8) :
    (beByte (u x) 0).toBitVec.getLsbD i = x.getLsbD (24 + i) := by
  rw [beByte_bit _ 0 i (by decide) hi, u_bit _ _ (by omega)]

/-- What the rows establish about the byte strings of a trace. -/
structure Decoded (sh : Shape) (ad cdj : List UInt8) (e : Vector UInt32 8) : Prop where
  cdj_len : cdj.length = sh.cdjLen
  ad_len : ad.length = 37
  /-- `e = SHA-256(authenticatorData ‖ SHA-256(clientDataJSON))`. -/
  digest : sha256 (ad ++ sha256 cdj) = digestBytes e
  cdj_prefix : cdj.take sh.pfx.length = sh.pfx
  rp : rpIdHash ad = sh.rpHash
  up : hasFlag ad flagUP = true
  uv : sh.requireUV = true → hasFlag ad flagUV = true
  at_clear : hasFlag ad flagAT = false
  ed_clear : hasFlag ad flagED = false
  bs_be : hasFlag ad flagBS = true → hasFlag ad flagBE = true
  counter : counterOk (signCount ad) sh.stored = true

theorem counterOk_zero (c : Nat) : counterOk c 0 = true := by
  cases c <;> simp [counterOk]

/-- **Soundness of the assertion rows.** -/
theorem webauthnRows_sound (sh : Shape) (w : Nat → BitVec 64) (h : ∀ r ∈ webauthnRows sh, r.Sat w)
    (hpfx : sh.pfx.length ≤ sh.cdjLen) (hrp : sh.rpHash.length = 32) (hst : sh.stored < 2 ^ 32) :
    Decoded sh (adOf sh w) (cdjOf sh w) (eVec sh w) := by
  have hcdjRows : ∀ r ∈ hashRows 0 sh.kc sh.cdjLen, r.Sat w := fun r hr => h r (by simp [webauthnRows, hr])
  have hmsgRows : ∀ r ∈ hashRows sh.mb 1 69, r.Sat w := fun r hr => h r (by simp [webauthnRows, hr])
  have hlinkRows : ∀ r ∈ hashLinkRows sh, r.Sat w := fun r hr => h r (by simp [webauthnRows, hr])
  have hpfxRows : ∀ r ∈ pfxRows sh, r.Sat w := fun r hr => h r (by simp [webauthnRows, hr])
  have hrpRows : ∀ r ∈ rpRows sh, r.Sat w := fun r hr => h r (by simp [webauthnRows, hr])
  have hflag : (flagRow sh).Sat w := h _ (by simp [webauthnRows])
  have hbsRows : ∀ r ∈ bsRows sh, r.Sat w := fun r hr => h r (by simp [webauthnRows, hr])
  have hcntRows : ∀ r ∈ cntRows sh, r.Sat w := fun r hr => h r (by simp [webauthnRows, hr])
  have adlen := length_adOf sh w
  have cdjlen := length_cdjOf sh w
  have hF1 : sha256 (cdjOf sh w) = digestBytes (outVec (0 + 936 * sh.kc) w) :=
    hashRows_sound 0 sh.kc sh.cdjLen w rfl hcdjRows
  have hF2 : sha256 ((msgBytes sh.mb 2 w).take 69) = digestBytes (eVec sh w) :=
    hashRows_sound sh.mb 1 69 w (by decide) hmsgRows
  have hsplit : (msgBytes sh.mb 2 w).take 69 = adOf sh w ++ sha256 (cdjOf sh w) := by
    rw [hF1]
    apply list_ext_getD
    · rw [List.length_take, length_msgBytes, List.length_append, length_digestBytes, adlen]
      rfl
    · intro p hp
      rw [List.length_take, length_msgBytes] at hp
      have hp69 : p < 69 := by omega
      rw [getD_take _ 69 p hp69]
      by_cases h37 : p < 37
      · rw [getD_append_left (by rw [adlen]; exact h37), adOf, getD_take _ 37 p h37]
      · rw [getD_append_right (by rw [adlen]; omega), adlen]
        have hl := hashLink_sound sh w hlinkRows (p - 37) (by omega)
        have e : 37 + (p - 37) = p := by omega
        rw [e] at hl
        exact hl
  have hF : flags (adOf sh w) = beByte (u (w sh.fw)) 0 := flags_adOf sh w
  have hbits := flag_bits (beByte (u (w sh.fw)) 0)
  have hfb : ∀ i, i < 8 → (if sh.requireUV then 0xC5 else 0xC1 : Nat).testBit i = true →
      (beByte (u (w sh.fw)) 0).toBitVec.getLsbD i = (if sh.requireUV then 5 else 1 : Nat).testBit i :=
    fun i hi hm => byteMaskRow_bit (by decide) hflag i hi hm
  refine ⟨cdjlen, adlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hsplit]
    exact hF2
  · apply list_ext_getD
    · rw [List.length_take, cdjlen]
      omega
    · intro p hp
      rw [List.length_take, cdjlen] at hp
      have hp1 : p < sh.pfx.length := by omega
      rw [getD_take _ _ p hp1, cdjOf, getD_take _ _ p (by omega),
        msgBytes_getD _ _ _ p (by unfold Shape.kc; omega)]
      exact pinByteRow_sound (Nat.mod_lt _ (by decide))
        (hpfxRows _ (List.mem_map.2 ⟨p, List.mem_range.2 hp1, rfl⟩))
  · rw [rpIdHash]
    apply list_ext_getD
    · rw [List.length_take, adlen, hrp]
      rfl
    · intro p hp
      rw [List.length_take, adlen] at hp
      have hp1 : p < 32 := by omega
      rw [getD_take _ _ p hp1, adOf, getD_take _ _ p (by omega), msgBytes_getD _ _ _ p (by omega)]
      exact pinByteRow_sound (Nat.mod_lt _ (by decide))
        (hrpRows _ (List.mem_map.2 ⟨p, List.mem_range.2 hp1, rfl⟩))
  · rw [hasFlag, hF, hbits.1, hfb 0 (by decide) (by cases sh.requireUV <;> rfl)]
    cases sh.requireUV <;> rfl
  · intro huv
    rw [hasFlag, hF, hbits.2.1, hfb 2 (by decide) (by rw [huv]; rfl), huv]
    rfl
  · rw [hasFlag, hF, hbits.2.2.2.2.1, hfb 6 (by decide) (by cases sh.requireUV <;> rfl)]
    cases sh.requireUV <;> rfl
  · rw [hasFlag, hF, hbits.2.2.2.2.2, hfb 7 (by decide) (by cases sh.requireUV <;> rfl)]
    cases sh.requireUV <;> rfl
  · rw [hasFlag, hasFlag, hF, hbits.2.2.2.1, hbits.2.2.1, flag_word _ 4 (by decide),
      flag_word _ 3 (by decide)]
    exact bsRows_sound sh w hbsRows
  · by_cases hz : sh.stored = 0
    · rw [hz]
      exact counterOk_zero _
    · obtain ⟨hl, hlt⟩ := cntRows_sound sh w hz hst hcntRows
      have hc4 : ((adOf sh w).drop 33).take 4 =
          [beByte (u (w (sh.xb + 1))) 0, beByte (u (w (sh.xb + 1))) 1, beByte (u (w (sh.xb + 1))) 2,
            beByte (u (w (sh.xb + 1))) 3] := by
        apply list_ext_getD
        · rw [List.length_take, List.length_drop, adlen]
          rfl
        · intro p hp
          rw [List.length_take, List.length_drop, adlen] at hp
          have hp4 : p < 4 := by omega
          rw [getD_take _ 4 p hp4, getD_drop, adOf, getD_take _ 37 (33 + p) (by omega), ← hl p hp4]
          obtain h0 | h0 | h0 | h0 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
          all_goals (subst h0; rfl)
      rw [signCount, hc4, beNat_beBytes4]
      simp [counterOk, hlt]

/-! ## Refinement to the WebAuthn relation -/

/-- **Refinement.** A trace that satisfies `webauthnSlab sh`, for the shape of the statement `st`,
gives the `authenticatorData` and `clientDataJSON` of an assertion that verifies, once the three
checks outside this circuit hold of the same byte strings and digest: the `clientDataJSON`
grammar and members (`clientDataOk`), the key commitment, and the P-256 signature on the digest
`e` the circuit computes. -/
theorem webauthn_slab_refines (st : Statement) (sh : Shape) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (a : Assertion) (q : Nat × Nat)
    (hsat : (webauthnSlab sh).Sat pubIo w)
    (hpfx : sh.pfx.length ≤ sh.cdjLen) (hcdjLen : sh.cdjLen < 2 ^ 61)
    (hrp : sh.rpHash = sha256 st.rpId) (hrpLen : st.rpId.length < 2 ^ 61)
    (huv : sh.requireUV = st.requireUV) (hstored : sh.stored = st.storedSignCount.toNat)
    (had : a.authData = adOf sh w) (hcdj : a.clientDataJSON = cdjOf sh w)
    (hcd : clientDataOk a.clientDataJSON st.challenge st.originCps = true)
    (hblind : a.blind.length = 32) (hkeyLen : (a.credentialPublicKey ++ a.blind).length < 2 ^ 61)
    (hkey : sha256 (a.credentialPublicKey ++ a.blind) = st.keyCommitment.toList)
    (hq : es256Key a.credentialPublicKey = some q)
    (hsig : ecdsaP256Verify q (beNat (digestBytes (eVec sh w))) a.sigR a.sigS = true) :
    verifies st a = true := by
  have D := webauthnRows_sound sh w (webauthnSlab_rows hsat) hpfx (by rw [hrp, sha256_length])
    (by rw [hstored]; exact st.storedSignCount.toNat_lt)
  rw [← had, ← hcdj] at D
  have c1 : decide (37 ≤ a.authData.length) = true := by
    rw [D.ad_len]
    rfl
  have c2 : authDataShapeOk a.authData = true := by
    rw [authDataShapeOk, D.at_clear, D.ed_clear, D.ad_len]
    rfl
  have c3 : hashLengthsOk st a = true := by
    have h2 : a.clientDataJSON.length < 2 ^ 61 := by
      rw [D.cdj_len]
      exact hcdjLen
    have h3 : (signedMessage a).length < 2 ^ 61 := by
      rw [signedMessage, List.length_append, D.ad_len, sha256_length]
      decide
    rw [hashLengthsOk, decide_eq_true hrpLen, decide_eq_true h2, decide_eq_true h3,
      decide_eq_true hkeyLen]
    rfl
  have c5 : (rpIdHash a.authData == sha256 st.rpId) = true := by
    rw [D.rp, hrp]
    exact beq_self_eq_true _
  have c7 : (!st.requireUV || hasFlag a.authData flagUV) = true := by
    cases hu : st.requireUV
    · rfl
    · rw [D.uv (huv.trans hu)]
      rfl
  have c8 : (!hasFlag a.authData flagBS || hasFlag a.authData flagBE) = true := by
    cases hb : hasFlag a.authData flagBS
    · rfl
    · rw [D.bs_be hb]
      rfl
  have c9 : counterOk (signCount a.authData) st.storedSignCount.toNat = true := by
    rw [← hstored]
    exact D.counter
  have c10 : (a.blind.length == 32) = true := by
    rw [hblind]
    rfl
  have c11 : (sha256 (a.credentialPublicKey ++ a.blind) == st.keyCommitment.toList) = true := by
    rw [hkey]
    exact beq_self_eq_true _
  have hdig : sha256 (signedMessage a) = digestBytes (eVec sh w) := by
    rw [signedMessage]
    exact D.digest
  rw [verifies, c1, c2, c3, hcd, c5, D.up, c7, c8, c9, c10, c11, hq]
  simp only [Bool.and_self, Bool.true_and]
  rw [hdig]
  exact hsig

/-- The statement of the relation: a satisfying trace and the three outside checks give
`Relation st`. -/
theorem webauthn_slab_relation (st : Statement) (sh : Shape) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (a : Assertion) (q : Nat × Nat)
    (hsat : (webauthnSlab sh).Sat pubIo w)
    (hpfx : sh.pfx.length ≤ sh.cdjLen) (hcdjLen : sh.cdjLen < 2 ^ 61)
    (hrp : sh.rpHash = sha256 st.rpId) (hrpLen : st.rpId.length < 2 ^ 61)
    (huv : sh.requireUV = st.requireUV) (hstored : sh.stored = st.storedSignCount.toNat)
    (had : a.authData = adOf sh w) (hcdj : a.clientDataJSON = cdjOf sh w)
    (hcd : clientDataOk a.clientDataJSON st.challenge st.originCps = true)
    (hblind : a.blind.length = 32) (hkeyLen : (a.credentialPublicKey ++ a.blind).length < 2 ^ 61)
    (hkey : sha256 (a.credentialPublicKey ++ a.blind) = st.keyCommitment.toList)
    (hq : es256Key a.credentialPublicKey = some q)
    (hsig : ecdsaP256Verify q (beNat (digestBytes (eVec sh w))) a.sigR a.sigS = true) :
    Relation st :=
  ⟨a, webauthn_slab_refines st sh pubIo w a q hsat hpfx hcdjLen hrp hrpLen huv hstored had hcdj hcd
    hblind hkeyLen hkey hq hsig⟩

end PanZk.Passkey.WebAuthnSlab
