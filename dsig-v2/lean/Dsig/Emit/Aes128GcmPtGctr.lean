import Dsig.Emit.Aes128GcmPtRows

/-! # Soundness of the AES-128-GCM descriptor with the plaintext

`aes128GcmPtDescriptor_sound_key`: for an assignment satisfying `aes128GcmPtDescriptor m n` whose
public columns hold `iv`, the GHASH input of `(aad, ct)`, `tag`, the ciphertext `ct` and a
disclosure `disc`, the key `keyOf m pub w` and the plaintext `ptOf m n pub w ct.length` read from the
witness satisfy

* `aes128GcmTag (keyOf m pub w) iv aad ct = tag`,
* `ptOf m n pub w ct.length = gctr (keyOf m pub w) iv ct`, the plaintext of SP 800-38D §7.2, and
* every position `disc` discloses is a position of `ct`, and its byte in that plaintext is the
  disclosed byte.

Induction over the rows `16 c .. 16 c + 10` of `ctr` gives the AES state of counter block `c`
under the round keys of `aes` (`ctr_rounds`); row `16 c + 10` then holds the keystream block
`aesEncrypt (keyOf m pub w) (ctrBlock iv (c + 2))`, and its ciphertext and disclosure gates
relate it to the committed plaintext bits `pt`.
-/

namespace Dsig.Emit.Aes128Gcm

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect Dsig.Emit.RealCrypto

set_option autoImplicit false

theorem ctrBlock_getD (iv : List Nat) (N i : Nat) (hi : i < 16) :
    (ctrBlock iv N).getD i 0 = if i < 12 then iv.getD i 0 else (N >>> (8 * (15 - i))) % 256 :=
  mkBlock_getD _ i hi

theorem ctrBlock_lt {iv : List Nat} (hivb : ∀ b ∈ iv, b < 256) (N i : Nat) (hi : i < 16) :
    (ctrBlock iv N).getD i 0 < 256 := by
  rw [ctrBlock_getD iv N i hi]
  split
  · exact getD_lt_of_mem hivb i
  · exact Nat.mod_lt _ (by decide)

section

variable {m n : Nat} {pub w : TableAssignment}

/-- The S-box outputs of round `r` are the S-box of the state round `r - 1` left. -/
theorem cstate_in (hsat : Sat (aes128GcmPtDescriptor m n) pub w) (hn : n ≤ 2 ^ 20) {c r : Nat} (hc : c < n)
    (h1 : 1 ≤ r) (h2 : r ≤ 10) (i : Nat) (hi : i < 16) :
    cByte m n pub w (16 * c + r) "et" i = sbox (cByte m n pub w (16 * c + (r - 1)) "eo" i) := by
  obtain ⟨x, hx, hs⟩ := csb_row hsat hn hc h1 h2 i hi
  have e : (cByte m n pub w (16 * c + (r - 1)) "eo" i : Int) = x := (cchain_row hsat hn hc h1 h2 i hi).trans hx
  have e' : cByte m n pub w (16 * c + (r - 1)) "eo" i = x := by omega
  rw [hs, e']

/-- The state round `r` leaves is the round function of the state round `r - 1` left. -/
theorem cround_blk (hsat : Sat (aes128GcmPtDescriptor m n) pub w) (hn : n ≤ 2 ^ 20) {c r : Nat} (hc : c < n)
    (h1 : 1 ≤ r) (h2 : r ≤ 10) :
    cBlk m n pub w (16 * c + r) "eo" =
      aesRound (r == 10) (cBlk m n pub w (16 * c + (r - 1)) "eo") (cBlk m n pub w (16 * c + r) "k") := by
  have hR := blk_lt hc (show r < 16 by omega)
  have hT : ∀ i < 16, ∀ q, cByte m n pub w (16 * c + r) "et" (srIdx (colPos i q)) =
      roundIn (cBlk m n pub w (16 * c + (r - 1)) "eo") i q := fun i _ q => by
    rw [roundIn, cBlk_getD _ _ _ (srIdx_lt _), cstate_in hsat hn hc h1 h2 _ (srIdx_lt _)]
  show mkBlock (cByte m n pub w (16 * c + r) "eo") = _
  refine (eq_mkBlock (aesRound_length _ _ _) fun i hi => ?_).symm
  by_cases h10 : r = 10
  · subst h10
    have e0 : sbox ((cBlk m n pub w (16 * c + (10 - 1)) "eo").getD (srIdx i) 0) =
        cByte m n pub w (16 * c + 10) "et" (srIdx (colPos i 0)) := by
      rw [hT i hi 0, roundIn, colPos_zero i]
    rw [show (10 == 10) = true from rfl, aesRound_getD_last _ _ i hi, cBlk_getD _ _ _ hi, e0]
    refine byte_ext (xor_lt256 (cByte_lt _ _ _) (cByte_lt _ _ _)) (cByte_lt _ _ _) fun t ht => ?_
    simp only [Nat.testBit_xor, cByte_testBit _ _ _ _ ht]
    rw [cfr_bit hsat hc i hi t ht]
    simp only [xorAll, Bool.xor_false, cByte_testBit _ _ _ _ ht]
  · have h9 : r ≤ 9 := by omega
    rw [show (r == 10) = false from beq_eq_false_iff_ne.mpr h10, aesRound_getD_mid _ _ i hi,
      ← hT i hi 0, ← hT i hi 1, ← hT i hi 2, ← hT i hi 3, cBlk_getD _ _ _ hi]
    refine byte_ext (xor_lt256 (xor_lt256 (xor_lt256 (xor_lt256 (xtime_lt _)
      (xor_lt256 (xtime_lt _) (cByte_lt _ _ _))) (cByte_lt _ _ _)) (cByte_lt _ _ _)) (cByte_lt _ _ _))
      (cByte_lt _ _ _) fun t ht => ?_
    rw [cByte_testBit _ _ _ _ ht, cmc_bit hsat hc h1 h9 i hi t ht]
    simp only [Nat.testBit_xor, xtime_testBit _ (cByte_lt _ _ _) t ht, cByte_testBit _ _ _ _ ht,
      cd_bit hsat _ hR i hi (t - 1) (by omega), cd_bit hsat _ hR i hi 7 (by decide)]
    exact (mix_bit_core t ht _ _ _ _ _ _ _ _).symm

/-- Row `16 c`: `eo = ctrBlock iv (c + 2) ⊕ k`. -/
theorem cinit_blk (hsat : Sat (aes128GcmPtDescriptor m n) pub w) {iv : List Nat} (hciv : CtrIvEncoded n pub iv)
    (hivb : ∀ b ∈ iv, b < 256) {c : Nat} (hc : c < n) :
    cBlk m n pub w (16 * c + 0) "eo" = xorBlock (ctrBlock iv (c + 2)) (cBlk m n pub w (16 * c + 0) "k") := by
  show mkBlock (cByte m n pub w (16 * c + 0) "eo") = _
  refine (eq_mkBlock (mkBlock_length _) fun i hi => ?_).symm
  rw [mkBlock_getD _ i hi, cBlk_getD _ _ _ hi]
  refine byte_ext (xor_lt256 (ctrBlock_lt hivb _ i hi) (cByte_lt _ _ _)) (cByte_lt _ _ _) fun t ht => ?_
  rw [Nat.testBit_xor, cByte_testBit _ _ _ _ ht, cByte_testBit _ _ _ _ ht,
    cinit_bit hsat hciv hc _ (by omega), ctrBlock_getD iv (c + 2) i hi]
  by_cases hi12 : i < 12
  · have h96 : 8 * i + t < 96 := by omega
    simp only [hi12, h96, ↓reduceIte, div8 i t ht, mod8 i t ht, xorAll, Bool.xor_false]
  · have h96 : ¬ 8 * i + t < 96 := by omega
    simp only [hi12, h96, ↓reduceIte, div8 i t ht, mod8 i t ht, xorAll, Bool.xor_false,
      ctrBlock_getD [] (c + 2) i hi]

/-- Rows `16 c .. 16 c + 10` hold AES-128 on counter block `c` under the key of row `0` of `aes`. -/
theorem ctr_rounds (hsat : Sat (aes128GcmPtDescriptor m n) pub w) (hn : n ≤ 2 ^ 20) {iv : List Nat}
    (hiv : IvEncoded pub iv) (hciv : CtrIvEncoded n pub iv) (hivb : ∀ b ∈ iv, b < 256) {c : Nat} (hc : c < n) :
    ∀ r, r ≤ 10 → cBlk m n pub w (16 * c + r) "eo" = aesState (keyOf m pub w) (ctrBlock iv (c + 2)) r := by
  have hkey : ∀ r, r ≤ 10 → cBlk m n pub w (16 * c + r) "k" = roundKey (keyOf m pub w) r := fun r hr => by
    show _ = roundKey (aBlk m pub w 0 "k") r
    rw [← (rounds (sat_base hsat) hiv hivb r hr).1]
    exact mkBlock_congr fun i hi => ckey_row hsat hn hc hr i hi
  intro r hr
  induction r with
  | zero => rw [cinit_blk hsat hciv hivb hc, hkey 0 (Nat.zero_le _)]; rfl
  | succ r ih =>
    have e := cround_blk hsat hn hc (r := r + 1) (by omega) hr
    rw [Nat.add_sub_cancel] at e
    rw [e, ih (by omega), hkey (r + 1) hr]
    rfl

end

/-- The plaintext a witness commits to: byte `b` is byte `b % 16` of the `pt` bits on row
`16 (b / 16) + 10` of `ctr`. -/
def ptOf (m n : Nat) (pub w : TableAssignment) (len : Nat) : List Nat :=
  (List.range len).map fun b => cByte m n pub w (16 * (b / 16) + 10) "pt" (b % 16)

theorem ptOf_getD (m n : Nat) (pub w : TableAssignment) {len b : Nat} (hb : b < len) :
    (ptOf m n pub w len).getD b 0 = cByte m n pub w (16 * (b / 16) + 10) "pt" (b % 16) := by
  simp [ptOf, hb]

theorem gctr_getD (key iv data : List Nat) {b : Nat} (hb : b < data.length) :
    (gctr key iv data).getD b 0 =
      data.getD b 0 ^^^ (aesEncrypt key (ctrBlock iv (b / 16 + 2))).getD (b % 16) 0 := by
  simp [gctr, hb]

section

variable {m n : Nat} {pub w : TableAssignment}

/-- Plaintext byte `b` of the witness is ciphertext byte `b` XOR the keystream under `keyOf`. -/
theorem pt_byte (hsat : Sat (aes128GcmPtDescriptor m n) pub w) (hn : n ≤ 2 ^ 20) {iv ct : List Nat}
    (hiv : IvEncoded pub iv) (hciv : CtrIvEncoded n pub iv) (hivb : ∀ b ∈ iv, b < 256)
    (hct : ct.length ≤ 16 * n) (hctb : ∀ b ∈ ct, b < 256) (hcx : CtEncoded n pub ct)
    {b : Nat} (hb : b < ct.length) :
    cByte m n pub w (16 * (b / 16) + 10) "pt" (b % 16) = (gctr (keyOf m pub w) iv ct).getD b 0 := by
  have hc : b / 16 < n := by omega
  have hi : b % 16 < 16 := Nat.mod_lt _ (by decide)
  have hb' : 16 * (b / 16) + b % 16 = b := Nat.div_add_mod b 16
  have e := ct_byte hsat hcx hctb hc (b % 16) hi (by omega)
  rw [hb'] at e
  have ks : cByte m n pub w (16 * (b / 16) + 10) "eo" (b % 16) =
      (aesEncrypt (keyOf m pub w) (ctrBlock iv (b / 16 + 2))).getD (b % 16) 0 := by
    rw [← cBlk_getD _ _ _ hi, ctr_rounds hsat hn hiv hciv hivb hc 10 (Nat.le_refl _)]
    rfl
  rw [gctr_getD _ _ _ hb, e, ← ks, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- **The plaintext.** The committed plaintext is GCTR of the ciphertext under the committed key. -/
theorem ptOf_eq_gctr (hsat : Sat (aes128GcmPtDescriptor m n) pub w) (hn : n ≤ 2 ^ 20) {iv ct : List Nat}
    (hiv : IvEncoded pub iv) (hciv : CtrIvEncoded n pub iv) (hivb : ∀ b ∈ iv, b < 256)
    (hct : ct.length ≤ 16 * n) (hctb : ∀ b ∈ ct, b < 256) (hcx : CtEncoded n pub ct) :
    ptOf m n pub w ct.length = gctr (keyOf m pub w) iv ct := by
  apply List.ext_getElem (by simp [ptOf, gctr])
  intro b h1 h2
  have hb : b < ct.length := by simpa [ptOf] using h1
  have e1 := ptOf_getD m n pub w hb
  have e2 := pt_byte hsat hn hiv hciv hivb hct hctb hcx hb
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at e1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at e2
  rw [e1, e2]

theorem lt_of_getD_some {disc : List (Option Nat)} {b v : Nat} (hv : disc.getD b none = some v) :
    b < disc.length := by
  rw [List.getD_eq_getElem?_getD] at hv
  by_cases hb : b < disc.length
  · exact hb
  · rw [List.getElem?_eq_none (by omega)] at hv
    cases hv

/-- **The disclosure.** A byte the public columns disclose is a byte of the ciphertext, and it is
the GCTR plaintext byte under the committed key. -/
theorem disclosed_byte (hsat : Sat (aes128GcmPtDescriptor m n) pub w) (hn : n ≤ 2 ^ 20) {iv ct : List Nat}
    {disc : List (Option Nat)} (hiv : IvEncoded pub iv) (hciv : CtrIvEncoded n pub iv)
    (hivb : ∀ b ∈ iv, b < 256) (hct : ct.length ≤ 16 * n) (hctb : ∀ b ∈ ct, b < 256)
    (hdl : disc.length ≤ 16 * n) (hcx : CtEncoded n pub ct) (hd : DiscEncoded n pub disc)
    {b v : Nat} (hv : disc.getD b none = some v) (hv256 : v < 256) :
    b < ct.length ∧ (gctr (keyOf m pub w) iv ct).getD b 0 = v := by
  have hbd := lt_of_getD_some hv
  have hc : b / 16 < n := by omega
  have hi : b % 16 < 16 := Nat.mod_lt _ (by decide)
  have hb' : 16 * (b / 16) + b % 16 = b := Nat.div_add_mod b 16
  have hv' : disc.getD (16 * (b / 16) + b % 16) none = some v := by rw [hb']; exact hv
  have hb : b < ct.length := by
    have := disc_in_ct hsat hcx hd hc (b % 16) hi hv'
    omega
  refine ⟨hb, ?_⟩
  rw [← pt_byte hsat hn hiv hciv hivb hct hctb hcx hb]
  exact (dp_byte hsat hd hc (b % 16) hi hv' hv256).symm

end

/-- **Soundness of `aes128GcmPtDescriptor`.** For a satisfying assignment whose public columns
hold `iv` (in `aes` and in `ctr`), the GHASH input of `(aad, ct)` (of `m` blocks), `tag`, the
ciphertext `ct` (at most `n` blocks) and the disclosure `disc`, the committed key `keyOf m pub w`
gives `(iv, aad, ct)` the tag `tag`, the committed plaintext `ptOf m n pub w ct.length` is
`gctr (keyOf m pub w) iv ct`, and every disclosed position is a position of the ciphertext whose
byte in that plaintext is the disclosed byte. -/
theorem aes128GcmPtDescriptor_sound_key (m n : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20) (hn : n ≤ 2 ^ 20)
    (pub w : TableAssignment) (iv aad ct tag : List Nat) (disc : List (Option Nat))
    (hlen : (ghashInput aad ct).length = 16 * m) (hct : ct.length ≤ 16 * n) (hdl : disc.length ≤ 16 * n)
    (hivb : ∀ b ∈ iv, b < 256) (hctb : ∀ b ∈ ct, b < 256) (htag : tag.length = 16)
    (htagb : ∀ b ∈ tag, b < 256) (hdb : ∀ b v, disc.getD b none = some v → v < 256)
    (hiv : IvEncoded pub iv) (hxb : XbEncoded m pub (ghashInput aad ct)) (htg : TagEncoded pub tag)
    (hciv : CtrIvEncoded n pub iv) (hcx : CtEncoded n pub ct) (hd : DiscEncoded n pub disc)
    (hsat : Sat (aes128GcmPtDescriptor m n) pub w) :
    aes128GcmTag (keyOf m pub w) iv aad ct = tag ∧
      ptOf m n pub w ct.length = gctr (keyOf m pub w) iv ct ∧
      ∀ b v, disc.getD b none = some v → b < ct.length ∧ (ptOf m n pub w ct.length).getD b 0 = v := by
  have hpt := ptOf_eq_gctr hsat hn hiv hciv hivb hct hctb hcx
  refine ⟨aes128GcmPtDescriptor_tag_key m n hm1 hm pub w iv aad ct tag hlen hivb htag htagb hiv hxb htg hsat,
    hpt, fun b v hv => ?_⟩
  rw [hpt]
  exact disclosed_byte hsat hn hiv hciv hivb hct hctb hdl hcx hd hv (hdb b v hv)

/-- **Soundness as decryption.** Under the same hypotheses the committed key opens
`(iv, aad, ct, tag)` under SP 800-38D §7.2 to the committed plaintext, whose disclosed bytes are
the public ones, at positions of the ciphertext. -/
theorem aes128GcmPtDescriptor_sound_open_key (m n : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20) (hn : n ≤ 2 ^ 20)
    (pub w : TableAssignment) (iv aad ct tag : List Nat) (disc : List (Option Nat))
    (hlen : (ghashInput aad ct).length = 16 * m) (hct : ct.length ≤ 16 * n) (hdl : disc.length ≤ 16 * n)
    (hivb : ∀ b ∈ iv, b < 256) (hctb : ∀ b ∈ ct, b < 256) (htag : tag.length = 16)
    (htagb : ∀ b ∈ tag, b < 256) (hdb : ∀ b v, disc.getD b none = some v → v < 256)
    (hiv : IvEncoded pub iv) (hxb : XbEncoded m pub (ghashInput aad ct)) (htg : TagEncoded pub tag)
    (hciv : CtrIvEncoded n pub iv) (hcx : CtEncoded n pub ct) (hd : DiscEncoded n pub disc)
    (hsat : Sat (aes128GcmPtDescriptor m n) pub w) :
    aes128GcmOpen (keyOf m pub w) iv aad ct tag = some (ptOf m n pub w ct.length) ∧
      ∀ b v, disc.getD b none = some v → b < ct.length ∧ (ptOf m n pub w ct.length).getD b 0 = v := by
  obtain ⟨ht, hp, hdisc⟩ := aes128GcmPtDescriptor_sound_key m n hm1 hm hn pub w iv aad ct tag disc hlen hct
    hdl hivb hctb htag htagb hdb hiv hxb htg hciv hcx hd hsat
  exact ⟨by simp [aes128GcmOpen, ht, hp], hdisc⟩

/-- The existential form: some key opens `(iv, aad, ct, tag)` to a plaintext whose disclosed bytes
are the public ones, all inside the ciphertext. -/
theorem aes128GcmPtDescriptor_sound (m n : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20) (hn : n ≤ 2 ^ 20)
    (pub w : TableAssignment) (iv aad ct tag : List Nat) (disc : List (Option Nat))
    (hlen : (ghashInput aad ct).length = 16 * m) (hct : ct.length ≤ 16 * n) (hdl : disc.length ≤ 16 * n)
    (hivb : ∀ b ∈ iv, b < 256) (hctb : ∀ b ∈ ct, b < 256) (htag : tag.length = 16)
    (htagb : ∀ b ∈ tag, b < 256) (hdb : ∀ b v, disc.getD b none = some v → v < 256)
    (hiv : IvEncoded pub iv) (hxb : XbEncoded m pub (ghashInput aad ct)) (htg : TagEncoded pub tag)
    (hciv : CtrIvEncoded n pub iv) (hcx : CtEncoded n pub ct) (hd : DiscEncoded n pub disc)
    (hsat : Sat (aes128GcmPtDescriptor m n) pub w) :
    ∃ key pt : List Nat, key.length = 16 ∧ (∀ b ∈ key, b < 256) ∧
      aes128GcmOpen key iv aad ct tag = some pt ∧
      ∀ b v, disc.getD b none = some v → b < ct.length ∧ pt.getD b 0 = v := by
  obtain ⟨hopen, hdisc⟩ := aes128GcmPtDescriptor_sound_open_key m n hm1 hm hn pub w iv aad ct tag disc hlen
    hct hdl hivb hctb htag htagb hdb hiv hxb htg hciv hcx hd hsat
  exact ⟨keyOf m pub w, ptOf m n pub w ct.length, keyOf_length m pub w, keyOf_lt m pub w, hopen, hdisc⟩


/-! ## Public columns computed by the receiver -/

/-- Find a declared public column by the same family names and lengths
used by the descriptor. No decimal string parser is needed. -/
private def splitColumn (col : String) : String × Nat :=
  let iv := (List.range 96).map (fun i => ("iv", i))
  let bytes := ["tag", "cx", "cm", "dm", "dp"].flatMap fun f =>
    (List.range 16).map (fun i => (f, i))
  ((iv ++ bytes).find? fun p => bitCol p.1 p.2 == col).getD ("", 0)

set_option maxRecDepth 8192 in
private theorem ivColumn : ∀ i : Fin 96, splitColumn (bitCol "iv" i.val) = ("iv", i.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem byteColumns : ∀ i : Fin 16,
    splitColumn (bitCol "tag" i.val) = ("tag", i.val) ∧
    splitColumn (bitCol "cx" i.val) = ("cx", i.val) ∧
    splitColumn (bitCol "cm" i.val) = ("cm", i.val) ∧
    splitColumn (bitCol "dm" i.val) = ("dm", i.val) ∧
    splitColumn (bitCol "dp" i.val) = ("dp", i.val) := by
  decide +kernel

/-- The tag and plaintext receivers use the same IV. The GHASH input is
derived from the very ciphertext used to lay out the counter rows. -/
def receiverColumns (iv aad ct tag : List Nat) (disc : List (Option Nat)) : TableAssignment :=
  fun tbl col row =>
    let ivBit := fun i : Nat => ((iv.getD (i / 8) 0).testBit (i % 8)).toNat
    let k := splitColumn col
    let b := 16 * (row / 16) + k.2
    let d := disc.getD b none
    Fp61.ofNat (
      if tbl = "aes" then
        if row = 0 ∧ k.1 = "iv" then ivBit k.2
        else if row = 11 ∧ k.1 = "tag" then tag.getD k.2 0 else 0
      else if tbl = "gh" ∧ col = "xb" then
        ((blockBits (blockAt (ghashInput aad ct) (row / 128))).getD (row % 128) false).toNat
      else if tbl = "ctr" then
        if row % 16 = 0 ∧ k.1 = "iv" then ivBit k.2
        else if row % 16 = 10 then
          if k.1 = "cx" then ct.getD b 0
          else if k.1 = "cm" then (if b < ct.length then 1 else 0)
          else if k.1 = "dm" then (if d.isSome then 1 else 0)
          else if k.1 = "dp" then d.getD 0 else 0
        else 0
      else 0)

theorem receiverColumns_encoded (m n : Nat) (iv aad ct tag : List Nat) (disc : List (Option Nat)) :
    let pub := receiverColumns iv aad ct tag disc
    IvEncoded pub iv ∧ XbEncoded m pub (ghashInput aad ct) ∧ TagEncoded pub tag ∧
      CtrIvEncoded n pub iv ∧ CtEncoded n pub ct ∧ DiscEncoded n pub disc := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hk : splitColumn (bitCol "iv" i) = ("iv", i) := ivColumn ⟨i, hi⟩
    simp [receiverColumns, hk]
  · intro i _ j hj
    have hdiv : (128 * i + j) / 128 = i := by omega
    have hmod : (128 * i + j) % 128 = j := by omega
    simp [receiverColumns, hdiv, hmod]
  · intro i hi
    have ht : splitColumn (bitCol "tag" i) = ("tag", i) := (byteColumns ⟨i, hi⟩).1
    simp [receiverColumns, ht]
  · intro c _ i hi
    have hk : splitColumn (bitCol "iv" i) = ("iv", i) := ivColumn ⟨i, hi⟩
    simp [receiverColumns, hk]
  · intro c _ i hi
    have hdiv : (16 * c + 10) / 16 = c := by omega
    have hmod : (16 * c + 10) % 16 = 10 := by omega
    have hx : splitColumn (bitCol "cx" i) = ("cx", i) := (byteColumns ⟨i, hi⟩).2.1
    have hm : splitColumn (bitCol "cm" i) = ("cm", i) := (byteColumns ⟨i, hi⟩).2.2.1
    simp [receiverColumns, hx, hm, hdiv, hmod]
  · intro c _ i hi
    have hdiv : (16 * c + 10) / 16 = c := by omega
    have hmod : (16 * c + 10) % 16 = 10 := by omega
    have hm : splitColumn (bitCol "dm" i) = ("dm", i) := (byteColumns ⟨i, hi⟩).2.2.2.1
    have hp : splitColumn (bitCol "dp" i) = ("dp", i) := (byteColumns ⟨i, hi⟩).2.2.2.2
    simp [receiverColumns, hm, hp, hdiv, hmod]

/-- Authenticated decryption and disclosure on the receiver's actual public columns. -/
theorem receiver_open_key (m n : Nat) (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ 20) (hn : n ≤ 2 ^ 20)
    (w : TableAssignment) (iv aad ct tag : List Nat) (disc : List (Option Nat))
    (hlen : (ghashInput aad ct).length = 16 * m) (hct : ct.length ≤ 16 * n) (hdl : disc.length ≤ 16 * n)
    (hivb : ∀ b ∈ iv, b < 256) (hctb : ∀ b ∈ ct, b < 256) (htag : tag.length = 16)
    (htagb : ∀ b ∈ tag, b < 256) (hdb : ∀ b v, disc.getD b none = some v → v < 256)
    (hsat : Sat (aes128GcmPtDescriptor m n) (receiverColumns iv aad ct tag disc) w) :
    let pub := receiverColumns iv aad ct tag disc
    aes128GcmOpen (keyOf m pub w) iv aad ct tag = some (ptOf m n pub w ct.length) ∧
      ∀ b v, disc.getD b none = some v → b < ct.length ∧ (ptOf m n pub w ct.length).getD b 0 = v := by
  obtain ⟨hi, hx, ht, hc, hm', hd⟩ := receiverColumns_encoded m n iv aad ct tag disc
  exact aes128GcmPtDescriptor_sound_open_key m n hm1 hm hn _ w iv aad ct tag disc hlen hct hdl
    hivb hctb htag htagb hdb hi hx ht hc hm' hd hsat

end Dsig.Emit.Aes128Gcm
