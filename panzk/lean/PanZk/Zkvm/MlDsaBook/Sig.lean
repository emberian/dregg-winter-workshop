-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Row

/-!
# Region 16 (`sigSrc`): full ML-DSA-65 signature verification contract

Proves `sig_region` for `sigProg`, composing Regions `1`–`15` (`sponge`, `ntts`, `range`, `chal`,
`unpack`, `field`, `expand`, `block`, `reject`, `ball`, `hint`, `row`, `mult`) into FIPS 204
`mldsa65Decoded` and `PanZk.Bushel.PqQuorumWallet.opened`.
-/

namespace PanZk.Zkvm.MlDsaBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW w64 recAt readD_bwp)
open PanZk.Bushel.PqSmartWallet (Bytes DecSig walletCtx mldsa65 mldsa65Decoded mldsa65_sigEncode)
open PanZk.Bushel.PqQuorumWallet (dgB dgB_inj deviceName opened opened_iff signedBytes)
open Dsig.Emit.MlDsa (q gamma1 beta omega ctildeBytes dBits kRows lCols Poly tab tab_getD ntt
  nttUpTo_congr ntt_eq_imp useHint sampleInBall sumRange zModQ wHatCoeff wApprox w1Encode zNormOk
  hintWeight w1Of verifyDecoded rejNttPoly expandA pkT1 muOf shake256 shakePad readBits)

set_option autoImplicit false

/-! ## Auxiliary helpers for `sigProg` -/

theorem bwp_joinW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {gVal : Bool} {x y : W .u64} {n : Nat} {es : ESt}
    (hx : x.id < n) (hy : y.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (sigProg.joinW x y) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ V o.id = (V x.id >>> 32) ^^^ (V y.id <<< 32)) := by
  unfold sigProg.joinW
  mstep a ha
  mstep b hb
  refine (SemBWP.of_semWP (wp_xorW (by widx) (by widx))).weaken ?_
  intro o n' _ _ ⟨_, bo, _, ho⟩
  exact ⟨by omega, bo, by rw [ho, ha, hb, show (32 : UInt8).toNat = 32 from rfl]⟩

private theorem wordByte_join (x y : Word) (k : Nat) (hk : k < 8) :
    wordByte ((x >>> 32) ^^^ (y <<< 32)) k =
      if k < 4 then wordByte x (k + 4) else wordByte y (k - 4) := by
  apply uint8_eq_of_testBit
  intro b hb
  rw [wordByte_testBit, decide_eq_true hb, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h4 : k < 4
  · simp only [h4, ite_true, wordByte_testBit, decide_eq_true hb, Bool.true_and,
      show 8 * k + b < 32 by omega, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.xor_false]
    congr 1; omega
  · simp only [h4, ite_false, wordByte_testBit, decide_eq_true hb, Bool.true_and,
      show 8 * k + b < 64 by omega, show ¬ (8 * k + b < 32) by omega, decide_false, Bool.not_false, decide_true, Bool.true_and,
      BitVec.getLsbD_of_ge x (32 + (8 * k + b)) (by omega), Bool.false_xor]
    congr 1; omega

private theorem walletCtx_high_zero (k : Nat) (hk : 32 ≤ k) (hk64 : k < 64) :
    (0x31762f74#64 : Word).getLsbD k = false :=
  (by decide : ∀ i : Fin 64, 32 ≤ i.val → (0x31762f74#64 : Word).getLsbD i.val = false) ⟨k,hk64⟩ hk

private theorem wordByte_shl32_xor (x c : Word) (hc : ∀ i, 32 ≤ i → i < 64 → c.getLsbD i = false)
    (k : Nat) (hk : k < 8) :
    wordByte ((x <<< 32) ^^^ c) k =
      if k < 4 then wordByte c k else wordByte x (k - 4) := by
  apply uint8_eq_of_testBit
  intro b hb
  rw [wordByte_testBit, decide_eq_true hb, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft]
  by_cases h4 : k < 4
  · simp only [h4, ite_true, wordByte_testBit, decide_eq_true hb, Bool.true_and,
      show 8 * k + b < 32 by omega, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_xor]
  · simp only [h4, ite_false, wordByte_testBit, decide_eq_true hb, Bool.true_and,
      show 8 * k + b < 64 by omega, show ¬ (8 * k + b < 32) by omega, decide_false, Bool.not_false, decide_true, Bool.true_and,
      hc (8 * k + b) (by omega) (by omega), Bool.xor_false]
    congr 1; omega

private theorem wordByte_shr32 (x : Word) (k : Nat) (hk : k < 8) :
    wordByte (x >>> 32) k = if k < 4 then wordByte x (k + 4) else 0 := by
  apply uint8_eq_of_testBit
  intro b hb
  rw [wordByte_testBit, decide_eq_true hb, Bool.true_and, BitVec.getLsbD_ushiftRight]
  by_cases h4 : k < 4
  · simp only [h4, ite_true, wordByte_testBit, decide_eq_true hb, Bool.true_and]
    congr 1; omega
  · simp only [h4, ite_false, BitVec.getLsbD_of_ge x (32 + (8 * k + b)) (by omega)]
    change false = Nat.testBit 0 b
    simp

private theorem rejNttPoly_lt_q {rho : List UInt8} {r s : Nat} {poly : Array Nat}
    (h : rejNttPoly rho r s = some poly) : ∀ j, j < 256 → poly.getD j 0 < q := by
  unfold rejNttPoly at h
  dsimp only at h
  split at h
  · rename_i hsz
    injection h with hEq
    subst hEq
    have hinv : ∀ (l : List Nat) (acc : Array Nat),
        (∀ j, j < acc.size → acc.getD j 0 < q) →
        ∀ j, j < (l.foldl (fun (a : Array Nat) i =>
          let v := readBits (Dsig.Emit.MlDsa.shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray (24 * i) 23
          if a.size < 256 ∧ v < q then a.push v else a) acc).size →
        (l.foldl (fun (a : Array Nat) i =>
          let v := readBits (Dsig.Emit.MlDsa.shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray (24 * i) 23
          if a.size < 256 ∧ v < q then a.push v else a) acc).getD j 0 < q := by
      intro l
      induction l with
      | nil => intro acc hacc j hj; exact hacc j hj
      | cons i is ih =>
        intro acc hacc j hj
        simp only [List.foldl_cons] at hj ⊢
        apply ih _ ?_ j hj
        intro k hk
        let v := readBits (Dsig.Emit.MlDsa.shake128 (rho ++ [UInt8.ofNat s, UInt8.ofNat r]) (168 * 6)).toArray (24 * i) 23
        by_cases hcond : acc.size < 256 ∧ v < q
        · rw [if_pos hcond] at hk ⊢
          by_cases hlt : k < acc.size
          · have : (acc.push v).getD k 0 = acc.getD k 0 := by
              simp [Array.getD, Array.getElem_push, hlt, show k < acc.size + 1 by omega]
            rw [this]; exact hacc k hlt
          · have heq : k = acc.size := by simp at hk; omega
            subst heq
            have : (acc.push v).getD acc.size 0 = v := by simp [Array.getD]
            rw [this]; exact hcond.2
        · rw [if_neg hcond] at hk ⊢
          exact hacc k hk
    intro j hj
    exact hinv (List.range 336) #[] (fun _ h0 => absurd h0 (by simp)) j (by rw [hsz]; exact hj)
  · cases h

private theorem expandA_lt_q {rho : List UInt8} {aHat : Nat → Nat → Nat → Nat}
    (h : expandA rho = some aHat) (r s j : Nat) (hr : r < kRows) (hs : s < lCols) (hj : j < 256) :
    aHat r s j < q := by
  unfold expandA at h
  dsimp only at h
  split at h
  · rename_i hall
    injection h with hEq
    subst hEq
    rw [List.all_eq_true] at hall
    have hidx : r * lCols + s < kRows * lCols := by unfold kRows lCols at *; omega
    have hmem : rejNttPoly rho ((r * lCols + s) / lCols) ((r * lCols + s) % lCols) ∈
        (List.range (kRows * lCols)).map (fun n => rejNttPoly rho (n / lCols) (n % lCols)) :=
      List.mem_map.2 ⟨r * lCols + s, List.mem_range.2 hidx, rfl⟩
    have hisSome := hall _ hmem
    cases hrej : rejNttPoly rho ((r * lCols + s) / lCols) ((r * lCols + s) % lCols) with
    | none => rw [hrej] at hisSome; cases hisSome
    | some poly =>
      have hget : (((List.range (kRows * lCols)).map (fun n => rejNttPoly rho (n / lCols) (n % lCols))).map
          (fun p => p.getD #[])).toArray.getD (r * lCols + s) #[] = poly := by
        rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
          List.getElem?_map, List.getElem?_range hidx]
        simp only [Option.map_some, Option.getD_some, hrej]
      dsimp only
      rw [hget]
      exact rejNttPoly_lt_q hrej j hj
  · cases h

private theorem readBits_lt_two_pow (bs : Array UInt8) (off : Nat) :
    ∀ width, readBits bs off width < 2 ^ width
  | 0 => by simp [readBits, sumRange]
  | w + 1 => by
    have ih := readBits_lt_two_pow bs off w
    unfold readBits at ih ⊢
    rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ, Nat.pow_succ, Nat.shiftLeft_eq]
    have hbit : ((bs.getD ((off + w) / 8) 0).toNat >>> ((off + w) % 8) % 2) ≤ 1 := by omega
    have := Nat.mul_le_mul_right (2 ^ w) hbit
    omega

private theorem pkT1_lt_1024 (pk : Bytes) (r j : Nat) : pkT1 pk r j < 1024 :=
  readBits_lt_two_pow pk.toArray _ 10

/-- Subtracting q preserves the residue for every word. The encoded
interval is exactly the strict norm test on the signed coefficient. -/
private theorem zModQ_sub_q (v : Nat) :
    zModQ ((v : Int) - (q : Int)) = v % q ∧
    ((7856326 ≤ v ∧ v < 8904509) ↔
      -((gamma1 - beta : Nat) : Int) < (v : Int) - q ∧
      (v : Int) - q < ((gamma1 - beta : Nat) : Int)) := by
  unfold zModQ q gamma1 beta
  omega

/-- The encoded coefficients just outside either end both fail the
verifier's strict norm check. -/
#tooth tooth_z_strict_endpoints :
    zNormOk (fun _ _ => (7856325 : Int) - q) = false ∧
    zNormOk (fun _ _ => (8904509 : Int) - q) = false := by
  decide

private theorem ntt_eq_of_mod_q (a b : Poly) (h : ∀ j, j < 256 → a.getD j 0 % q = b.getD j 0 % q)
    (j : Nat) (hj : j < 256) : (ntt a).getD j 0 = (ntt b).getD j 0 := by
  have h1 := nttUpTo_congr a b h 8 (Nat.le_refl 8) j hj
  have ha := Dsig.Emit.MlDsa.nttUpTo_lt a 8 j (by decide)
  have hb := Dsig.Emit.MlDsa.nttUpTo_lt b 8 j (by decide)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

private theorem hintWeight_le_1536 (h : Nat → Nat → Bool) : hintWeight h ≤ 1536 := by
  unfold hintWeight kRows
  have hrow : ∀ r, sumRange 256 (fun j => if h r j then 1 else 0) ≤ 256 := fun r =>
    Dsig.Emit.MlDsa.sumRange_le 256 _ (fun _ _ => by split <;> omega)
  have h6 : ∀ n (f : Nat → Nat), (∀ i, i < n → f i ≤ 256) → sumRange n f ≤ 256 * n := by
    intro n f hf
    induction n with
    | zero => simp [sumRange]
    | succ n ih =>
      rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ, Nat.mul_succ]
      have := ih (fun i hi => hf i (by omega))
      have := hf n (by omega)
      omega
  exact h6 6 _ (fun r _ => hrow r)

private theorem deviceName_length (pk : Bytes) : (deviceName pk).length = 32 := by
  unfold deviceName Dsig.Emit.MlDsa.shake256 Dsig.Emit.MlDsa.shake
  rw [List.length_take, List.length_take, shakeSqueeze_length]
  decide

/-! ## Region 16 contract (`sigC`) and proof (`sig_region`) -/

/-- The decoded challenge, centered response and hint bits at the signature buffer. -/
def signatureAt (mem : Heap) (b : Word) : DecSig :=
  ⟨arrBytes mem (b + w64 aHash) 48,
   fun s j => ((polyVal mem (b + w64 (aPoly + 1152 * s)) j).toNat : Int) - (q : Int),
   fun r j => (polyVal mem (b + w64 (aHints + 128 * r)) j).getLsbD 0⟩

/-- Region 16 contract: given valid NTT roots at `roots`, `sigProg` witnesses a 1,952-byte
ML-DSA-65 public key `pk` whose device name is `devDg` (`cs[0..3]`) and a decoded ML-DSA-65
signature `σ` of `signedBytes d` (`cs[4..7]`), hence `PqQuorumWallet.opened` holds. -/
def sigC : RegionContract := fun mem b roots cs _ =>
  RootsOk mem roots →
    let devDg : Dg := ⟨cs.getD 0 0#64, cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64⟩
    let d : Dg := ⟨cs.getD 4 0#64, cs.getD 5 0#64, cs.getD 6 0#64, cs.getD 7 0#64⟩
    ∃ (pk : Bytes) (σ : DecSig),
      pk = arrBytes mem b 1952 ∧ σ = signatureAt mem b ∧
      dgB (deviceName pk) = devDg ∧
      mldsa65Decoded pk (signedBytes d) σ ∧
      opened (deviceName pk) (signedBytes d) (pk ++ σ.encode) = true

/-- If a device name `dev : Bytes` (32 bytes) has block `dgB dev = devDg`, then `sigC` yields a
byte opening accepted by `PqQuorumWallet.pq.sv dev (signedBytes d)`. -/
theorem sigC_opens {mem : Heap} {b roots : Word} {devDg d : Dg} {dev : Bytes}
    (hdevLen : dev.length = 32) (hdevDg : dgB dev = devDg)
    (hRoots : RootsOk mem roots)
    (hsig : sigC mem b roots (devDg.words ++ d.words) 0#64) :
    ∃ a : Bytes, PanZk.Bushel.PqQuorumWallet.pq.sv dev (signedBytes d) a = true := by
  have hcs : (⟨(devDg.words ++ d.words).getD 0 0#64, (devDg.words ++ d.words).getD 1 0#64,
      (devDg.words ++ d.words).getD 2 0#64, (devDg.words ++ d.words).getD 3 0#64⟩ : Dg) = devDg ∧
      (⟨(devDg.words ++ d.words).getD 4 0#64, (devDg.words ++ d.words).getD 5 0#64,
      (devDg.words ++ d.words).getD 6 0#64, (devDg.words ++ d.words).getD 7 0#64⟩ : Dg) = d := by
    cases devDg; cases d; exact ⟨rfl, rfl⟩
  obtain ⟨pk, σ, _, _, hdg, _, hop⟩ := hsig hRoots
  rw [hcs.1] at hdg
  rw [hcs.2] at hop
  have heq : deviceName pk = dev := dgB_inj (deviceName_length pk) hdevLen (hdg.trans hdevDg.symm)
  rw [heq] at hop
  exact ⟨pk ++ σ.encode, hop⟩

/-! ### Byte-padding proofs for the four sponges of `sigProg` -/

private theorem pk_pad_bytes (mem : Heap) (b : Word)
    (ht0 : wd mem b 244 = 0x1F#64)
    (htMid : ∀ k, 1 ≤ k → k < 10 → wd mem b (244 + k) = 0#64)
    (ht10 : wd mem b 254 = 0x8000000000000000#64) :
    ∀ i, i < 136 * 15 → (shakePad 136 (arrBytes mem b 1952)).getD i 0 = wordByte (wd mem b (i / 8)) (i % 8) := by
  have hpad : shakePad 136 (arrBytes mem b 1952) =
      arrBytes mem b 1952 ++ [0x1F] ++ List.replicate 86 0 ++ [0x80] := by
    unfold shakePad; rw [arrBytes_length]; rfl
  rw [hpad]
  intro i hi
  by_cases h1952 : i < 1952
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [arrBytes_length]; omega),
      List.getElem?_append_left (by simp [arrBytes_length]; omega),
      List.getElem?_append_left (by simp [arrBytes_length]; omega),
      ← List.getD_eq_getElem?_getD, arrBytes_getD _ _ _ _ h1952]
  · by_cases h1952eq : i = 1952
    · subst h1952eq
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [arrBytes_length]),
        List.getElem?_append_left (by simp [arrBytes_length]),
        List.getElem?_append_right (by simp [arrBytes_length])]
      simp [arrBytes_length, ht0, wordByte]
    · by_cases h2039 : i < 2039
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [arrBytes_length]; omega),
          List.getElem?_append_right (by simp [arrBytes_length]; omega)]
        simp only [List.length_append, arrBytes_length, List.length_singleton,
          List.getElem?_replicate, show i - (1952 + 1) < 86 by omega, ite_true, Option.getD_some]
        by_cases h244 : i / 8 = 244
        · rw [h244, ht0]
          have : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
          rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
        · by_cases h254 : i / 8 = 254
          · rw [h254, ht10]
            have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
            rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
          · have hmid := htMid (i / 8 - 244) (by omega) (by omega)
            rw [show 244 + (i / 8 - 244) = i / 8 by omega] at hmid
            rw [hmid, wordByte_zero]
      · have hi2039 : i = 2039 := by omega
        subst hi2039
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [arrBytes_length])]
        simp [arrBytes_length, ht10, wordByte]

private theorem mu_pad_bytes (pk : Bytes) (tr : Nat → Word) (d : Dg)
    (htr : ∀ i, i < 64 → (shake256 pk 64).getD i 0 = wordByte (tr (i / 8)) (i % 8)) :
    let st : Nat → Word := fun j =>
      if j < 8 then tr j
      else if j = 8 then 0x2f67676572641200#64
      else if j = 9 then 0x656c6c61772d7170#64
      else if j = 10 then (d.a <<< 32) ^^^ 0x31762f74#64
      else if j = 11 then (d.a >>> 32) ^^^ (d.b <<< 32)
      else if j = 12 then (d.b >>> 32) ^^^ (d.c <<< 32)
      else if j = 13 then (d.c >>> 32) ^^^ (d.d <<< 32)
      else if j = 14 then d.d >>> 32
      else if j = 16 then 0x801F000000000000#64
      else 0#64
    ∀ i, i < 200 →
      (if i < 136 then
        (shakePad 136 (shake256 pk 64 ++ ([0, UInt8.ofNat walletCtx.length] ++ walletCtx ++ signedBytes d))).getD i 0
       else 0) = wordByte (st (i / 8)) (i % 8) := by
  intro st i hi
  have htrLen : (shake256 pk 64).length = 64 := by
    unfold shake256 Dsig.Emit.MlDsa.shake; rw [List.length_take, shakeSqueeze_length]; decide
  have hsbLen : (signedBytes d).length = 50 := by
    simp [signedBytes, PanZk.Bushel.PqSmartWallet.le_length]
  have hctxLen : ([0, UInt8.ofNat walletCtx.length] ++ walletCtx).length = 20 := by decide
  have hmsgLen : (shake256 pk 64 ++ ([0, UInt8.ofNat walletCtx.length] ++ walletCtx ++ signedBytes d)).length = 134 := by
    simp [htrLen, hsbLen, walletCtx]
  have hpad : shakePad 136 (shake256 pk 64 ++ ([0, UInt8.ofNat walletCtx.length] ++ walletCtx ++ signedBytes d)) =
      shake256 pk 64 ++ ([0, UInt8.ofNat walletCtx.length] ++ walletCtx) ++ signedBytes d ++ [0x1F, 0x80] := by
    unfold shakePad; rw [hmsgLen]; simp [List.append_assoc]
  rw [hpad]
  by_cases h64 : i < 64
  · simp only [show i < 136 by omega, ite_true, st, show i / 8 < 8 by omega]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [htrLen, hsbLen, walletCtx]; omega),
      List.getElem?_append_left (by simp [htrLen, walletCtx]; omega),
      List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, htr i h64]
  · by_cases h84 : i < 84
    · simp only [show i < 136 by omega, ite_true]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [htrLen, hsbLen, walletCtx]; omega),
        List.getElem?_append_left (by simp [htrLen, walletCtx]; omega),
        List.getElem?_append_right (by omega), htrLen]
      have : i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨
             i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨
             i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl
      all_goals
        simp +decide only [st, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, ite_true, ite_false]
      all_goals
        rw [wordByte_shl32_xor d.a 0x31762f74#64 walletCtx_high_zero _ (by decide), if_pos (by decide)]
        decide
    · by_cases h116 : i < 116
      · simp only [show i < 136 by omega, ite_true]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [htrLen, hsbLen, walletCtx]; omega),
          List.getElem?_append_right (by simp [htrLen, walletCtx]; omega)]
        simp only [List.length_append, htrLen, hctxLen, ← List.getD_eq_getElem?_getD]
        have hsbGet : ∀ k, k < 32 →
            (signedBytes d).getD k 0 =
              if k < 8 then wordByte d.a k
              else if k < 16 then wordByte d.b (k - 8)
              else if k < 24 then wordByte d.c (k - 16)
              else wordByte d.d (k - 24) := fun k hk => by
          unfold signedBytes
          by_cases hk8 : k < 8
          · simp only [hk8, ite_true]
            rw [Dsig.Emit.MlDsa.ByteBridge.getD_append_left _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; exact hk8),
              wordByte_le8 d.a k hk8]
          · by_cases hk16 : k < 16
            · simp only [hk8, hk16, ite_false, ite_true]
              rw [Dsig.Emit.MlDsa.ByteBridge.getD_append_right_of_le _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
                PanZk.Bushel.PqSmartWallet.le_length,
                Dsig.Emit.MlDsa.ByteBridge.getD_append_left _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
                wordByte_le8 d.b (k - 8) (by omega)]
            · by_cases hk24 : k < 24
              · simp only [hk8, hk16, hk24, ite_false, ite_true]
                rw [Dsig.Emit.MlDsa.ByteBridge.getD_append_right_of_le _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
                  PanZk.Bushel.PqSmartWallet.le_length,
                  Dsig.Emit.MlDsa.ByteBridge.getD_append_right_of_le _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
                  PanZk.Bushel.PqSmartWallet.le_length,
                  Dsig.Emit.MlDsa.ByteBridge.getD_append_left _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
                  show k - 8 - 8 = k - 16 by omega, wordByte_le8 d.c (k - 16) (by omega)]
              · simp only [hk8, hk16, hk24, ite_false]
                rw [Dsig.Emit.MlDsa.ByteBridge.getD_append_right_of_le _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
                  PanZk.Bushel.PqSmartWallet.le_length,
                  Dsig.Emit.MlDsa.ByteBridge.getD_append_right_of_le _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
                  PanZk.Bushel.PqSmartWallet.le_length,
                  Dsig.Emit.MlDsa.ByteBridge.getD_append_right_of_le _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
                  PanZk.Bushel.PqSmartWallet.le_length,
                  Dsig.Emit.MlDsa.ByteBridge.getD_append_left _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
                  show k - 8 - 8 - 8 = k - 24 by omega, wordByte_le8 d.d (k - 24) (by omega)]
        rw [hsbGet (i - (64 + 20)) (by omega)]
        have hiDiv : i / 8 = 10 ∨ i / 8 = 11 ∨ i / 8 = 12 ∨ i / 8 = 13 ∨ i / 8 = 14 := by omega
        rcases hiDiv with hq | hq | hq | hq | hq
        · rw [hq]; simp +decide only [st, show ¬ (10 < 8) by decide, ite_true, ite_false]
          rw [wordByte_shl32_xor d.a 0x31762f74#64 walletCtx_high_zero (i % 8) (Nat.mod_lt _ (by decide))]
          simp only [show ¬ (i % 8 < 4) by omega, show i - (64 + 20) < 8 by omega, ite_true, ite_false]
          congr 1; omega
        · rw [hq]; simp +decide only [st, show ¬ (11 < 8) by decide, ite_true, ite_false]
          rw [wordByte_join d.a d.b (i % 8) (Nat.mod_lt _ (by decide))]
          by_cases h4 : i % 8 < 4
          · simp only [h4, show i - (64 + 20) < 8 by omega, ite_true]; congr 1; omega
          · simp only [h4, show ¬ (i - (64 + 20) < 8) by omega, show i - (64 + 20) < 16 by omega, ite_false, ite_true]
            congr 1; omega
        · rw [hq]; simp +decide only [st, show ¬ (12 < 8) by decide, ite_true, ite_false]
          rw [wordByte_join d.b d.c (i % 8) (Nat.mod_lt _ (by decide))]
          by_cases h4 : i % 8 < 4
          · simp only [h4, show ¬ (i - (64 + 20) < 8) by omega, show i - (64 + 20) < 16 by omega, ite_false, ite_true]
            congr 1; omega
          · simp only [h4, show ¬ (i - (64 + 20) < 8) by omega, show ¬ (i - (64 + 20) < 16) by omega,
              show i - (64 + 20) < 24 by omega, ite_false, ite_true]
            congr 1; omega
        · rw [hq]; simp +decide only [st, show ¬ (13 < 8) by decide, ite_true, ite_false]
          rw [wordByte_join d.c d.d (i % 8) (Nat.mod_lt _ (by decide))]
          by_cases h4 : i % 8 < 4
          · simp only [h4, show ¬ (i - (64 + 20) < 8) by omega, show ¬ (i - (64 + 20) < 16) by omega,
              show i - (64 + 20) < 24 by omega, ite_false, ite_true]
            congr 1; omega
          · simp only [h4, show ¬ (i - (64 + 20) < 8) by omega, show ¬ (i - (64 + 20) < 16) by omega,
              show ¬ (i - (64 + 20) < 24) by omega, ite_false]
            congr 1; omega
        · rw [hq]; simp +decide only [st, show ¬ (14 < 8) by decide, ite_true, ite_false]
          rw [wordByte_shr32 d.d (i % 8) (Nat.mod_lt _ (by decide))]
          simp only [show i % 8 < 4 by omega, show ¬ (i - (64 + 20) < 8) by omega,
            show ¬ (i - (64 + 20) < 16) by omega, show ¬ (i - (64 + 20) < 24) by omega, ite_true, ite_false]
          congr 1; omega
      · by_cases h134 : i < 134
        · simp only [show i < 136 by omega, ite_true]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [htrLen, hsbLen, walletCtx]; omega),
            List.getElem?_append_right (by simp [htrLen, walletCtx]; omega)]
          simp only [List.length_append, htrLen, hctxLen, ← List.getD_eq_getElem?_getD]
          have hsbZero : (signedBytes d).getD (i - (64 + 20)) 0 = 0 := by
            unfold signedBytes
            rw [Dsig.Emit.MlDsa.ByteBridge.getD_append_right_of_le _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
              PanZk.Bushel.PqSmartWallet.le_length,
              Dsig.Emit.MlDsa.ByteBridge.getD_append_right_of_le _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
              PanZk.Bushel.PqSmartWallet.le_length,
              Dsig.Emit.MlDsa.ByteBridge.getD_append_right_of_le _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
              PanZk.Bushel.PqSmartWallet.le_length,
              Dsig.Emit.MlDsa.ByteBridge.getD_append_right_of_le _ _ _ (by rw [PanZk.Bushel.PqSmartWallet.le_length]; omega),
              PanZk.Bushel.PqSmartWallet.le_length]
            change (List.replicate 18 (0 : UInt8)).getD _ 0 = 0
            simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate,
              show i - (64 + 20) - 8 - 8 - 8 - 8 < 18 by omega, ite_true, Option.getD_some]
          rw [hsbZero]
          have hiDiv : i / 8 = 14 ∨ i / 8 = 15 ∨ i / 8 = 16 := by omega
          rcases hiDiv with hq | hq | hq
          · rw [hq]; simp +decide only [st, show ¬ (14 < 8) by decide, ite_true, ite_false]
            rw [wordByte_shr32 d.d (i % 8) (Nat.mod_lt _ (by decide)), if_neg (by omega)]
          · rw [hq]; simp +decide only [st, show ¬ (15 < 8) by decide, ite_false, wordByte_zero]
          · rw [hq]; simp +decide only [st, show ¬ (16 < 8) by decide, ite_true, ite_false]
            have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 := by omega
            rcases this with h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
        · by_cases h136 : i < 136
          · simp only [h136, ite_true]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [htrLen, hsbLen, walletCtx]; omega)]
            simp only [List.length_append, htrLen, hctxLen, hsbLen]
            have : i = 134 ∨ i = 135 := by omega
            rcases this with rfl | rfl <;> simp +decide only [st, Nat.reduceDiv, Nat.reduceLT, ite_true, ite_false]
          · simp only [h136, ite_false]
            have hge17 : 17 ≤ i / 8 := by omega
            simp only [st, show ¬ (i / 8 < 8) by omega, show i / 8 ≠ 8 by omega, show i / 8 ≠ 9 by omega,
              show i / 8 ≠ 10 by omega, show i / 8 ≠ 11 by omega, show i / 8 ≠ 12 by omega,
              show i / 8 ≠ 13 by omega, show i / 8 ≠ 14 by omega, show i / 8 ≠ 16 by omega,
              ite_false, wordByte_zero]

private theorem w1_pad_bytes (mem : Heap) (wBase : Word) (mu : Bytes) (w1 : Nat → Nat → Nat)
    (hmuLen : mu.length = 64)
    (hmu : ∀ i, i < 64 → mu.getD i 0 = wordByte (wd mem wBase (i / 8)) (i % 8))
    (hw1 : ∀ r k, r < 6 → k < 128 →
      wordByte (wd mem (wBase + 4#64 + w64 (8 * r)) (k / 8)) (k % 8) =
        UInt8.ofNat (w1 r (2 * k) + 16 * w1 r (2 * k + 1)))
    (ht0 : wd mem wBase 104 = 0x1F#64)
    (htMid : ∀ k, 1 ≤ k → k < 14 → wd mem wBase (104 + k) = 0#64)
    (ht14 : wd mem wBase 118 = 0x8000000000000000#64) :
    ∀ i, i < 136 * 7 →
      (shakePad 136 (mu ++ w1Encode w1)).getD i 0 = wordByte (wd mem wBase (i / 8)) (i % 8) := by
  have hw1Len : (w1Encode w1).length = 768 := by simp [w1Encode, kRows]
  have hpad : shakePad 136 (mu ++ w1Encode w1) =
      mu ++ w1Encode w1 ++ [0x1F] ++ List.replicate 118 0 ++ [0x80] := by
    unfold shakePad; rw [List.length_append, hmuLen, hw1Len]; rfl
  rw [hpad]
  intro i hi
  by_cases h64 : i < 64
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
      List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
      List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
      List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, hmu i h64]
  · by_cases h832 : i < 832
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
        List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
        List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
        List.getElem?_append_right (by omega), hmuLen]
      simp only [w1Encode, kRows, List.getElem?_map, List.getElem?_range (show i - 64 < 6 * 128 by omega),
        Option.map_some, Option.getD_some]
      have hrow := hw1 ((i - 64) / 128) ((i - 64) % 128) (by omega) (Nat.mod_lt _ (by decide))
      rw [BitVec.add_assoc, show (4#64 : Word) = w64 4 from rfl, ← w64_add, wd_shift] at hrow
      rw [← hrow,
        show 2 * (4 + 8 * ((i - 64) / 128)) + (i - 64) % 128 / 8 = i / 8 by omega,
        show (i - 64) % 128 % 8 = i % 8 by omega]
    · by_cases h832eq : i = 832
      · subst h832eq
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hmuLen, hw1Len]),
          List.getElem?_append_left (by simp [hmuLen, hw1Len]),
          List.getElem?_append_right (by simp [hmuLen, hw1Len])]
        simp [hmuLen, hw1Len, ht0, wordByte]
      · by_cases h951 : i < 951
        · rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hmuLen, hw1Len]; omega),
            List.getElem?_append_right (by simp [hmuLen, hw1Len]; omega)]
          simp only [List.length_append, hmuLen, hw1Len, List.length_singleton,
            List.getElem?_replicate, show i - (64 + 768 + 1) < 118 by omega, ite_true, Option.getD_some]
          by_cases h104 : i / 8 = 104
          · rw [h104, ht0]
            have : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
            rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
          · by_cases h118 : i / 8 = 118
            · rw [h118, ht14]
              have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
              rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
            · have hmid := htMid (i / 8 - 104) (by omega) (by omega)
              rw [show 104 + (i / 8 - 104) = i / 8 by omega] at hmid
              rw [hmid, wordByte_zero]
        · have hi951 : i = 951 := by omega
          subst hi951
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hmuLen, hw1Len])]
          simp [hmuLen, hw1Len, ht14, wordByte]

private theorem ct_pad_bytes (mem : Heap) (hBase : Word) :
    let st : Nat → Word := fun j =>
      if j < 6 then wd mem hBase j
      else if j = 6 then 0x1F#64
      else if j = 16 then 0x8000000000000000#64
      else 0#64
    ∀ i, i < 200 →
      (if i < 136 then (shakePad 136 (arrBytes mem hBase 48)).getD i 0 else 0) =
        wordByte (st (i / 8)) (i % 8) := by
  intro st i hi
  have hpad : shakePad 136 (arrBytes mem hBase 48) =
      arrBytes mem hBase 48 ++ [0x1F] ++ List.replicate 86 0 ++ [0x80] := by
    unfold shakePad; rw [arrBytes_length]; rfl
  rw [hpad]
  by_cases h48 : i < 48
  · simp only [show i < 136 by omega, ite_true, st, show i / 8 < 6 by omega]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [arrBytes_length]; omega),
      List.getElem?_append_left (by simp [arrBytes_length]; omega),
      List.getElem?_append_left (by simp [arrBytes_length]; omega),
      ← List.getD_eq_getElem?_getD, arrBytes_getD _ _ _ _ h48]
  · by_cases h48eq : i = 48
    · subst h48eq
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [arrBytes_length]),
        List.getElem?_append_left (by simp [arrBytes_length]),
        List.getElem?_append_right (by simp [arrBytes_length])]
      simp [arrBytes_length, st, wordByte]
    · by_cases h135 : i < 135
      · simp only [show i < 136 by omega, ite_true]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [arrBytes_length]; omega),
          List.getElem?_append_right (by simp [arrBytes_length]; omega)]
        simp only [List.length_append, arrBytes_length, List.length_singleton,
          List.getElem?_replicate, show i - (48 + 1) < 86 by omega, ite_true, Option.getD_some]
        by_cases h6 : i / 8 = 6
        · rw [h6]; simp only [st, show ¬ (6 < 6) by decide, ite_true, ite_false]
          have : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
          rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
        · by_cases h16 : i / 8 = 16
          · rw [h16]; simp only [st, show ¬ (16 < 6) by decide, ite_true, ite_false]
            have : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 := by omega
            rcases this with h' | h' | h' | h' | h' | h' | h' <;> (rw [h']; decide)
          · simp only [st, show ¬ (i / 8 < 6) by omega, h6, h16, ite_false, wordByte_zero]
      · by_cases h135eq : i = 135
        · subst h135eq
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [arrBytes_length])]
          simp [arrBytes_length, st, wordByte]
        · simp only [show ¬ (i < 136) by omega, st, show ¬ (i / 8 < 6) by omega,
            show i / 8 ≠ 6 by omega, show i / 8 ≠ 16 by omega, ite_false, wordByte_zero]

/-! ### `sig_region` -/

private theorem mappedWires (V : Nat → Word) (ws : List (W .u64)) :
    ws.map (fun w => V w.id) = vs V ws := rfl

private theorem asW64 (n : Nat) : BitVec.ofNat 64 n = w64 n := rfl

private theorem mapRangePoly_getD (f : Nat → Poly) {i n : Nat} (hi : i < n) :
    ((Array.range n).map f).getD i #[] = f i := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hi])]
  simp only [Option.getD_some, Array.getElem_map, Array.getElem_range]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem sig_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₁ : K 1 = spongeC) (h₄ : K 4 = nttsC) (h₆ : K 6 = chalC) (h₉ : K 9 = expandC)
    (h₁₂ : K 12 = ballC) (h₁₄ : K 14 = rowC) (h₁₆ : K 16 = sigC) :
    RegionSatisfiesContract book sponge K sigSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₆]
  unfold sigProg
  mstep b hb
  mstep roots hroots
  mstep zero h0
  mstep one h1
  mstep yes hyes
  mstep pad hpad
  mstep stop hstop
  mstep ks hks
  -- Key hash & name
  refine (bwp_cellsW (by widx) 6 (aKey + 122) (Nat.le_refl _)).step ?_
  intro tail _ _ _ ⟨_, btail, ltail, htail⟩
  refine (bwp_sameL rfl (tail.take 11) (pad :: (List.replicate 9 zero ++ [stop]))
    (fun w hw => btail w (List.mem_of_mem_take hw))
    (fun w hw => by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | ⟨_, rfl⟩ | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, hsameTail⟩
  mstep o₀ ho₀
  mstep c15 hc15
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, rfl⟩ | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallS0, _⟩
  refine (bwp_cellsW (by widx) 4 (aOut + 154) (Nat.le_refl _)).step ?_
  intro tr _ _ _ ⟨_, btr, ltr, htr⟩
  refine (bwp_sameL rfl (carried 0 4) tr (below_carried (by omega)) btr).step ?_
  intro _ _ _ _ ⟨_, hsameDev⟩
  -- Message hash mu
  mstep w₈ hw₈
  mstep w₉ hw₉
  mstep w₁₀ hw₁₀
  mstep d₀ hd₀
  mstep m₁₀ hm₁₀
  refine (bwp_joinW (by widx) (by widx)).step ?_
  intro m₁₁ _ _ _ ⟨_, bm₁₁, hm₁₁⟩
  refine (bwp_joinW (by widx) (by widx)).step ?_
  intro m₁₂ _ _ _ ⟨_, bm₁₂, hm₁₂⟩
  refine (bwp_joinW (by widx) (by widx)).step ?_
  intro m₁₃ _ _ _ ⟨_, bm₁₃, hm₁₃⟩
  mstep m₁₄ hm₁₄
  mstep m₁₆ hm₁₆
  mstep o₁ ho₁
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with (((hw | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) | rfl | rfl | rfl)
    · exact Nat.lt_of_lt_of_le (btr w hw) (by omega)
    all_goals widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallS1, _⟩
  refine (bwp_cellsW (by widx) 4 (aOut + 165) (Nat.le_refl _)).step ?_
  intro mu _ _ _ ⟨_, bmu, lmu, hmu⟩
  refine (bwp_cellsW (by widx) 4 aW1 (Nat.le_refl _)).step ?_
  intro mu' _ _ _ ⟨_, bmu', lmu', hmu'⟩
  refine (bwp_sameL rfl mu mu' (Below.mono' bmu (by omega)) bmu').step ?_
  intro _ _ _ _ ⟨_, hsameMu⟩
  -- Challenge hash c_tilde
  refine (bwp_cellsW (by widx) 8 (aW1 + 52) (Nat.le_refl _)).step ?_
  intro tail' _ _ _ ⟨_, btail', ltail', htail'⟩
  refine (bwp_sameL rfl (tail'.take 15) (pad :: (List.replicate 13 zero ++ [stop]))
    (fun w hw => btail' w (List.mem_of_mem_take hw))
    (fun w hw => by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | ⟨_, rfl⟩ | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, hsameTail'⟩
  mstep wPtr hwPtr
  mstep o₂ ho₂
  mstep c7 hc7
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, rfl⟩ | rfl | rfl | rfl <;> widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallS2, _⟩
  refine (bwp_cellsW (by widx) 3 (aOut + 242) (Nat.le_refl _)).step ?_
  intro hW _ _ _ ⟨_, bhW, lhW, hhW⟩
  refine (bwp_cellsW (by widx) 3 aHash (Nat.le_refl _)).step ?_
  intro ct _ _ _ ⟨_, bct, lct, hct⟩
  refine (bwp_sameL rfl hW ct (Below.mono' bhW (by omega)) bct).step ?_
  intro _ _ _ _ ⟨_, hsameCt⟩
  -- SampleInBall & chal
  mstep o₃ ho₃
  mstep two htwo
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with (((((hw | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl | rfl | rfl)
    · exact Nat.lt_of_lt_of_le (bct w hw) (by omega)
    all_goals widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallS3, _⟩
  refine (bwp_cellsW (by widx) 9 (aOut + 253) (Nat.le_refl _)).step ?_
  intro s₀ _ _ _ ⟨_, bs₀, ls₀, hs₀⟩
  refine (bwp_cellsW (by widx) 9 (aOut + 264) (Nat.le_refl _)).step ?_
  intro s₁ _ _ _ ⟨_, bs₁, ls₁, hs₁⟩
  mstep from_ hfrom
  mstep bytes hbytes
  mstep hot hhot
  mstep kb hkb
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ((hw | ⟨_, rfl⟩) | rfl | rfl | rfl | rfl) | (hw | hw)
    · exact Nat.lt_of_lt_of_le (bs₀ w (List.mem_of_mem_take hw)) (by omega)
    · widx
    · widx
    · widx
    · widx
    · widx
    · exact Nat.lt_of_lt_of_le (bs₀ w (List.mem_of_mem_drop (List.mem_of_mem_take hw))) (by omega)
    · exact Nat.lt_of_lt_of_le (bs₁ w (List.mem_of_mem_take hw)) (by omega))).step ?_
  intro e _ _ _ ⟨_, be, hcallBall, _⟩
  mstep e' he'
  refine (readD_bwp (by widx)).step ?_
  intro pos _ _ _ ⟨_, bpos, hpos⟩
  refine (readD_bwp (by widx)).step ?_
  intro neg _ _ _ ⟨_, bneg, hneg⟩
  mstep cPtr hcPtr
  mstep m128 hm128
  mstep kc hkc
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
      first | exact Nat.lt_of_lt_of_le bpos.a (by omega) | exact Nat.lt_of_lt_of_le bpos.b (by omega)
            | exact Nat.lt_of_lt_of_le bpos.c (by omega) | exact Nat.lt_of_lt_of_le bpos.d (by omega)
            | exact Nat.lt_of_lt_of_le bneg.a (by omega) | exact Nat.lt_of_lt_of_le bneg.b (by omega)
            | exact Nat.lt_of_lt_of_le bneg.c (by omega) | exact Nat.lt_of_lt_of_le bneg.d (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hcallChal, _⟩
  -- Matrix, transforms, rows
  refine (bwp_cellsW (by widx) 2 aKey (Nat.le_refl _)).step ?_
  intro rho _ _ _ ⟨_, brho, lrho, hrho⟩
  mstep o₄ ho₄
  mstep aPtr haPtr
  mstep c30 hc30
  mstep ke hke
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le (brho w hw) (by omega)
    all_goals widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallExp, _⟩
  mstep pPtr hPolyPtr
  mstep c18 hc18
  mstep kn hkn
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallNtts, _⟩
  mstep kPtr hkPtr
  mstep tPtr htPtr
  mstep hpPtr hhpPtr
  mstep gPtr hgPtr
  mstep w'Ptr hw'Ptr
  mstep zhPtr hzhPtr
  mstep six hsix
  mstep kr hkr
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> widx)).step ?_
  intro nHints _ _ _ ⟨_, bnHints, hcallRow, _⟩
  mstep most hmost
  mstep uLtHints hltHints
  refine .pure fun _ _ _ => ?_
  intro hRoots
  have eb : V b.id = a0 := hb.trans e0
  have eroots : V roots.id = a1 := hroots.trans e1
  let devDg : Dg := ⟨cs.getD 0 0#64, cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64⟩
  let d : Dg := ⟨cs.getD 4 0#64, cs.getD 5 0#64, cs.getD 6 0#64, cs.getD 7 0#64⟩
  let pk : Bytes := arrBytes mem a0 1952
  let ctilde : Bytes := arrBytes mem (a0 + w64 aHash) 48
  let z : Nat → Nat → Int := fun s j =>
    ((polyVal mem (a0 + w64 (aPoly + 1152 * s)) j).toNat : Int) - (q : Int)
  let h : Nat → Nat → Bool := fun r j =>
    (polyVal mem (a0 + w64 (aHints + 128 * r)) j).getLsbD 0
  let σ : DecSig := ⟨ctilde, z, h⟩
  -- 1. Key hash tr = shake256 pk 64 and deviceName pk = devDg
  have htrRun : SpongeRuns mem 15 (fun _ => 0#64) a0 false true (a0 + w64 aOut) := by
    have hcs0 := hcallS0 rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, eb, hc15] at hcs0
    dsimp only at hcs0
    have hrun := hcs0 (by decide)
    have hlist : vs V (List.replicate 25 zero ++ [zero, yes, o₀]) =
        List.replicate 25 0#64 ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 aOut] := by
      simp [vs, h0, hyes, ho₀, eb, w64]
    simp only [mappedWires, hlist] at hrun
    have h25 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 aOut]).getD 25 0#64 = 0#64 := rfl
    have h26 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 aOut]).getD 26 0#64 = 0xFFFFFFFFFFFFFFFF#64 := rfl
    have h27 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 aOut]).getD 27 0#64 = a0 + w64 aOut := rfl
    rw [h25, h26, h27] at hrun
    obtain ⟨st, hst0, hstk⟩ := hrun
    refine ⟨st, fun i hi => (hst0 i hi).trans ?_, hstk⟩
    dsimp only
    rw [getD_append_l (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ite_true, Option.getD_some]
  have hpkTail : wd mem a0 244 = 0x1F#64 ∧ (∀ k, 1 ≤ k → k < 10 → wd mem a0 (244 + k) = 0#64) ∧
      wd mem a0 254 = 0x8000000000000000#64 := by
    have hget : ∀ idx, idx < 11 → wd mem a0 (244 + idx) =
        (vs V (pad :: (List.replicate 9 zero ++ [stop]))).getD idx 0#64 := fun idx hidx => by
      have hs := hsameTail idx (by simp [ltail]; omega) (by simp; omega)
      rw [vs_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx,
        ← List.getD_eq_getElem?_getD, htail idx (by omega), eb] at hs
      simpa only [aKey, ite_true] using hs
    have hlist : vs V (pad :: (List.replicate 9 zero ++ [stop])) =
        0x1F#64 :: (List.replicate 9 0#64 ++ [0x8000000000000000#64]) := by
      simp [vs, hpad, h0, hstop]
    refine ⟨by rw [hget 0 (by decide), hlist]; rfl, fun k hk1 hk10 => ?_,
      by rw [hget 10 (by decide), hlist]; rfl⟩
    rw [hget k (by omega), hlist]
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have htrEq : shake256 pk 64 = arrBytes mem (a0 + w64 (aOut + 154)) 64 := by
    have hres := (spongeRuns_shake256_absorb (by decide) htrRun pk (by simp [pk, arrBytes_length])
      (pk_pad_bytes mem a0 hpkTail.1 hpkTail.2.1 hpkTail.2.2)).2 64 (by decide)
    rw [BitVec.add_assoc, ← w64_add] at hres
    exact hres
  have hdevEq : dgB (deviceName pk) = devDg := by
    have htake : deviceName pk = arrBytes mem (a0 + w64 (aOut + 154)) 32 := by
      unfold deviceName; rw [htrEq]
      apply List.ext_getElem (by simp [arrBytes_length])
      intro i hi1 hi2
      simp [arrBytes]
    rw [htake, dgB_arrBytes_32]
    have hwd : ∀ j, j < 4 → wd mem (a0 + w64 (aOut + 154)) j = cs.getD j 0#64 := fun j hj => by
      have hs := hsameDev j (by simp [carried]; omega) (by rw [ltr]; omega)
      rw [vs_carried hj, hvc j (by omega), htr j (by omega), eb] at hs
      simpa only [ite_true, wd_shift, show 2 * (aOut + 154) + j = 2 * (aOut + 154) + j by rfl] using hs.symm
    have hwd0 := hwd 0 (by decide); have hwd1 := hwd 1 (by decide)
    have hwd2 := hwd 2 (by decide); have hwd3 := hwd 3 (by decide)
    exact Dg.ext hwd0 hwd1 hwd2 hwd3
  -- 2. Message hash mu = muOf pk ([0, 18] ++ walletCtx ++ signedBytes d)
  let mPrime : Bytes := [0, UInt8.ofNat walletCtx.length] ++ walletCtx ++ signedBytes d
  have hmuEq : muOf pk mPrime = arrBytes mem (a0 + w64 (aOut + 165)) 64 := by
    have hcs1 := hcallS1 rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, h0, h1] at hcs1
    dsimp only at hcs1
    have hrun := hcs1 (by decide)
    have htrWords : ∀ j, j < 8 → (vs V tr).getD j 0#64 = wd mem (a0 + w64 (aOut + 154)) j := fun j hj => by
      rw [htr j hj, eb, wd_shift]; rfl
    have htrBytes : ∀ i, i < 64 → (shake256 pk 64).getD i 0 = wordByte (wd mem (a0 + w64 (aOut + 154)) (i / 8)) (i % 8) := fun i hi => by
      rw [htrEq, arrBytes_getD _ _ _ _ hi]
    let stMu : Nat → Word := fun j =>
      if j < 8 then wd mem (a0 + w64 (aOut + 154)) j
      else if j = 8 then 0x2f67676572641200#64
      else if j = 9 then 0x656c6c61772d7170#64
      else if j = 10 then (d.a <<< 32) ^^^ 0x31762f74#64
      else if j = 11 then (d.a >>> 32) ^^^ (d.b <<< 32)
      else if j = 12 then (d.b >>> 32) ^^^ (d.c <<< 32)
      else if j = 13 then (d.c >>> 32) ^^^ (d.d <<< 32)
      else if j = 14 then d.d >>> 32
      else if j = 16 then 0x801F000000000000#64
      else 0#64
    have hltr : (vs V tr).length = 8 := by rw [vs_length, ltr]
    have hm10Eq : V m₁₀.id = (d.a <<< 32) ^^^ 0x31762f74#64 := by
      rw [hm₁₀, hd₀, hw₁₀, hvc 4 (by decide), show (32 : UInt8).toNat = 32 from rfl]
    have hm11Eq : V m₁₁.id = (d.a >>> 32) ^^^ (d.b <<< 32) := by
      rw [hm₁₁, hvc 4 (by decide), hvc 5 (by decide)]
    have hm12Eq : V m₁₂.id = (d.b >>> 32) ^^^ (d.c <<< 32) := by
      rw [hm₁₂, hvc 5 (by decide), hvc 6 (by decide)]
    have hm13Eq : V m₁₃.id = (d.c >>> 32) ^^^ (d.d <<< 32) := by
      rw [hm₁₃, hvc 6 (by decide), hvc 7 (by decide)]
    have hm14Eq : V m₁₄.id = d.d >>> 32 := by
      rw [hm₁₄, hvc 7 (by decide), show (32 : UInt8).toNat = 32 from rfl]
    have htailList : vs V ([w₈, w₉, m₁₀, m₁₁, m₁₂, m₁₃, m₁₄, zero, m₁₆] ++ List.replicate 8 zero ++ [zero, zero, o₁]) =
        [0x2f67676572641200#64, 0x656c6c61772d7170#64, (d.a <<< 32) ^^^ 0x31762f74#64,
          (d.a >>> 32) ^^^ (d.b <<< 32), (d.b >>> 32) ^^^ (d.c <<< 32), (d.c >>> 32) ^^^ (d.d <<< 32),
          d.d >>> 32, 0#64, 0x801F000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut + 165)] := by
      simp only [vs, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
        hw₈, hw₉, hm10Eq, hm11Eq, hm12Eq, hm13Eq, hm14Eq, h0, hm₁₆, ho₁, eb, w64]
    have hcs1List : vs V (tr ++ [w₈, w₉, m₁₀, m₁₁, m₁₂, m₁₃, m₁₄, zero, m₁₆] ++ List.replicate 8 zero ++ [zero, zero, o₁]) =
        vs V tr ++ vs V ([w₈, w₉, m₁₀, m₁₁, m₁₂, m₁₃, m₁₄, zero, m₁₆] ++ List.replicate 8 zero ++ [zero, zero, o₁]) := by
      simp only [vs_append, List.append_assoc]
    simp only [mappedWires, hcs1List, htailList] at hrun
    have h25 : (vs V tr ++ ([0x2f67676572641200#64, 0x656c6c61772d7170#64, (d.a <<< 32) ^^^ 0x31762f74#64,
        (d.a >>> 32) ^^^ (d.b <<< 32), (d.b >>> 32) ^^^ (d.c <<< 32), (d.c >>> 32) ^^^ (d.d <<< 32),
        d.d >>> 32, 0#64, 0x801F000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut + 165)])).getD 25 0#64 = 0#64 := by
      rw [getD_append_r (by omega), hltr]; rfl
    have h26 : (vs V tr ++ ([0x2f67676572641200#64, 0x656c6c61772d7170#64, (d.a <<< 32) ^^^ 0x31762f74#64,
        (d.a >>> 32) ^^^ (d.b <<< 32), (d.b >>> 32) ^^^ (d.c <<< 32), (d.c >>> 32) ^^^ (d.d <<< 32),
        d.d >>> 32, 0#64, 0x801F000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut + 165)])).getD 26 0#64 = 0#64 := by
      rw [getD_append_r (by omega), hltr]; rfl
    have h27 : (vs V tr ++ ([0x2f67676572641200#64, 0x656c6c61772d7170#64, (d.a <<< 32) ^^^ 0x31762f74#64,
        (d.a >>> 32) ^^^ (d.b <<< 32), (d.b >>> 32) ^^^ (d.c <<< 32), (d.c >>> 32) ^^^ (d.d <<< 32),
        d.d >>> 32, 0#64, 0x801F000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut + 165)])).getD 27 0#64 = a0 + w64 (aOut + 165) := by
      rw [getD_append_r (by omega), hltr]; rfl
    rw [h25, h26, h27] at hrun
    have hrun' : SpongeRuns mem 1 stMu 0#64 false false (a0 + w64 (aOut + 165)) := by
      obtain ⟨st, hst0, hstk⟩ := hrun
      refine ⟨st, fun i hi => (hst0 i hi).trans ?_, hstk⟩
      dsimp only
      by_cases hi8 : i < 8
      · rw [getD_append_l (by omega), htrWords i hi8]; simp [stMu, hi8]
      · rw [getD_append_r (by omega), hltr]
        have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨
               i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hmsgLt : (shake256 pk 64 ++ mPrime).length < 136 := by
      have h1' : (shake256 pk 64).length = 64 := by
        unfold shake256 Dsig.Emit.MlDsa.shake; rw [List.length_take, shakeSqueeze_length]; decide
      simp [mPrime, h1', walletCtx, signedBytes, PanZk.Bushel.PqSmartWallet.le_length]
    exact spongeRuns_oneBlock_eq (.inl rfl) hrun' (shake256 pk 64 ++ mPrime) hmsgLt
      (mu_pad_bytes pk (fun j => wd mem (a0 + w64 (aOut + 154)) j) d htrBytes) 64 (by decide)
  -- 3. SampleInBall & challenge polynomial c
  have hs3Stream : ∀ k j, k < 2 → j < 136 →
      (shake256 ctilde (136 * 2)).getD (136 * k + j) 0 =
        wordByte (wd mem (if k = 0 then a0 + w64 (aOut + 253) else a0 + w64 (aOut + 264)) (j / 8)) (j % 8) := by
    have hcs3 := hcallS3 rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, h0, htwo] at hcs3
    dsimp only at hcs3
    have hrun := hcs3 (by decide)
    have hlct : (vs V ct).length = 6 := by rw [vs_length, lct]
    have hctWords : ∀ j, j < 6 → (vs V ct).getD j 0#64 = wd mem (a0 + w64 aHash) j := fun j hj => by
      rw [hct j hj, eb, wd_shift]; rfl
    let stCt : Nat → Word := fun j =>
      if j < 6 then wd mem (a0 + w64 aHash) j
      else if j = 6 then 0x1F#64
      else if j = 16 then 0x8000000000000000#64
      else 0#64
    have htailList : vs V ([pad] ++ List.replicate 9 zero ++ [stop] ++ List.replicate 8 zero ++ [zero, zero, o₃]) =
        [0x1F#64] ++ List.replicate 9 0#64 ++ [0x8000000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut + 253)] := by
      simp [vs, hpad, h0, hstop, ho₃, eb, w64]
    have hcs3List : vs V (ct ++ [pad] ++ List.replicate 9 zero ++ [stop] ++ List.replicate 8 zero ++ [zero, zero, o₃]) =
        vs V ct ++ ([0x1F#64] ++ List.replicate 9 0#64 ++ [0x8000000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut + 253)]) := by
      rw [← htailList]; simp only [vs_append, List.append_assoc]
    simp only [mappedWires, hcs3List] at hrun
    have h25 : (vs V ct ++ ([0x1F#64] ++ List.replicate 9 0#64 ++ [0x8000000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut + 253)])).getD 25 0#64 = 0#64 := by
      rw [getD_append_r (by omega), hlct]; rfl
    have h26 : (vs V ct ++ ([0x1F#64] ++ List.replicate 9 0#64 ++ [0x8000000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut + 253)])).getD 26 0#64 = 0#64 := by
      rw [getD_append_r (by omega), hlct]; rfl
    have h27 : (vs V ct ++ ([0x1F#64] ++ List.replicate 9 0#64 ++ [0x8000000000000000#64] ++ List.replicate 8 0#64 ++ [0#64, 0#64, a0 + w64 (aOut + 253)])).getD 27 0#64 = a0 + w64 (aOut + 253) := by
      rw [getD_append_r (by omega), hlct]; rfl
    rw [h25, h26, h27] at hrun
    have hrun' : SpongeRuns mem 2 stCt 0#64 false false (a0 + w64 (aOut + 253)) := by
      obtain ⟨st, hst0, hstk⟩ := hrun
      refine ⟨st, fun i hi => (hst0 i hi).trans ?_, hstk⟩
      dsimp only
      by_cases hi6 : i < 6
      · rw [getD_append_l (by omega), hctWords i hi6]; simp [stCt, hi6]
      · rw [getD_append_r (by omega), hlct]
        have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
               i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hsq := spongeRuns_oneBlock_squeeze (.inl rfl) hrun' ctilde (by simp [ctilde, arrBytes_length])
      (ct_pad_bytes mem (a0 + w64 aHash))
    intro k j hk hj
    have h1' := hsq k j hk hj
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simpa [shake256, w64] using h1'
    ·
      rw [BitVec.add_assoc, ← w64_add] at h1'
      simpa only [shake256, show (1 : Nat) ≠ 0 by decide, ite_false, show aOut + 253 + 11 * 1 = aOut + 264 from rfl] using h1'
  have hBallRes : MasksDisjoint (valN (recAt mem (mem (V e.id)).1).words) (valN (recAt mem (mem (V e.id)).2).words) ∧
      sampleInBall 2 ctilde = some (maskPoly (valN (recAt mem (mem (V e.id)).1).words) (valN (recAt mem (mem (V e.id)).2).words)) := by
    have hcb := hcallBall rfl rfl
    have hr12 : (cBall).toNat = 12 := rfl
    rw [hkb, hr12, h₁₂, hfrom, hbytes] at hcb
    dsimp only at hcb
    have hs0_0 : vs V (s₀.take 1) = [wd mem (a0 + w64 (aOut + 253)) 0] := by
      apply list_eq_of_getD (by simp [vs_length, ls₀])
      intro i hi
      have hi0 : i = 0 := by simp [vs_length, ls₀] at hi; omega
      subst hi0
      rw [vs_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide),
        ← List.getD_eq_getElem?_getD, hs₀ 0 (by decide), eb, wd_shift]
      rfl
    have hs0_tail : vs V ((s₀.drop 1).take 16) = wordsAt mem (a0 + w64 (aOut + 253)) 1 16 := by
      apply list_eq_of_getD (by simp [vs_length, ls₀, wordsAt_length])
      intro i hi
      have hi16 : i < 16 := by simp [vs_length, ls₀] at hi; omega
      rw [vs_take, vs_drop, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi16, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD, hs₀ (1 + i) (by omega), eb, wordsAt_getD _ _ _ _ _ hi16, wd_shift]
      rfl
    have hs1_head : vs V (s₁.take 17) = wordsAt mem (a0 + w64 (aOut + 264)) 0 17 := by
      apply list_eq_of_getD (by simp [vs_length, ls₁, wordsAt_length])
      intro i hi
      have hi17 : i < 17 := by simp [vs_length, ls₁] at hi; omega
      rw [vs_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi17,
        ← List.getD_eq_getElem?_getD, hs₁ i (by omega), eb, wordsAt_getD _ _ _ _ _ hi17, wd_shift, Nat.zero_add]
      rfl
    have hcsB : vs V (s₀.take 1 ++ List.replicate 8 zero ++ [zero, zero, zero, hot] ++ ((s₀.drop 1).take 16 ++ s₁.take 17)) =
        wd mem (a0 + w64 (aOut + 253)) 0 :: List.replicate 8 0#64 ++ [0#64, 0#64, 0#64, 0x8000#64] ++
          (wordsAt mem (a0 + w64 (aOut + 253)) 1 16 ++ wordsAt mem (a0 + w64 (aOut + 264)) 0 17) := by
      simp only [vs_append, hs0_0, hs0_tail, hs1_head]
      simp only [vs, List.map_replicate, List.map_cons,
        List.map_nil, h0, hhot]
      rfl
    simp only [mappedWires, hcsB] at hcb
    exact ballC_to_sampleInBall hs3Stream hcb
  let cPoly : Poly := maskPoly (valN (recAt mem (mem (V e.id)).1).words) (valN (recAt mem (mem (V e.id)).2).words)
  have hcPolyEq : ∀ j, j < 256 → (polyVal mem (a0 + w64 (aPoly + 5760)) j).toNat = cPoly.getD j 0 := by
    have hcc := hcallChal rfl rfl
    have hr6 : (cChal).toNat = 6 := rfl
    rw [hkc, hr6, h₆, hcPtr, eb, hm128] at hcc
    simp only [mappedWires, vs_append] at hcc
    have hpW : vs V pos.wires = (recAt mem (mem (V e.id)).1).words := by
      have hp1 := hpos rfl
      dsimp only [W.toConsPtr] at he'
      rw [he'.1] at hp1
      rw [← hp1]
      rfl
    have hnW : vs V neg.wires = (recAt mem (mem (V e.id)).2).words := by
      have hn1 := hneg rfl
      dsimp only [W.toConsPtr] at he'
      rw [he'.2] at hn1
      rw [← hn1]
      rfl
    rw [hpW, hnW] at hcc
    have hcp := chalC_poly (by simp [Dg.words]) (by simp [Dg.words]) hcc
    intro j hj
    rw [show a0 + w64 (aPoly + 5760) = a0 + BitVec.ofNat 64 (aPoly + 5760) from rfl, hcp j hj]
    simp only [cPoly, maskPoly, tab_getD _ hj, signWord]
    cases (valN (recAt mem (mem (V e.id)).1).words).testBit j <;>
      cases (valN (recAt mem (mem (V e.id)).2).words).testBit j <;> decide
  -- 4. ExpandA(pk.take 32) = some aHat
  have hExpRes : ∃ aHat, expandA (pk.take 32) = some aHat ∧
      ∀ r s j, r < kRows → s < lCols → j < 256 →
        (polyVal mem (a0 + w64 aMatrix + w64 (128 * (5 * r + s))) j).toNat = aHat r s j := by
    have hce := hcallExp rfl rfl
    have hr9 : (cExpand).toNat = 9 := rfl
    rw [hke, hr9, h₉, ho₄, haPtr, eb] at hce
    dsimp only at hce
    have hrhoL : vs V (rho ++ [zero, zero, c30]) =
        [wd mem a0 0, wd mem a0 1, wd mem a0 2, wd mem a0 3, 0#64, 0#64, 30#64] := by
      rw [vs_append]
      have hrho4 : vs V rho = [wd mem a0 0, wd mem a0 1, wd mem a0 2, wd mem a0 3] := by
        apply list_eq_of_getD (by simp [vs_length, lrho])
        intro i hi
        have hi4 : i < 4 := by simp [vs_length, lrho] at hi; omega
        rw [hrho i hi4, eb]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      rw [hrho4]; simp [vs, h0, hc30]
    simp only [mappedWires, hrhoL] at hce
    have htake32 : pk.take 32 = arrBytes mem a0 32 := by
      unfold pk arrBytes
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp
    rw [htake32]
    exact expand_to_expandA (o := a0 + w64 (aOut + 275)) hce
  obtain ⟨aHat, hExpandA, hAVal⟩ := hExpRes
  -- 5. 18 NTTs and z range
  have hNtts := by
    have hcn := hcallNtts rfl rfl
    have hr4 : (cNtts).toNat = 4 := rfl
    rw [hkn, hr4, h₄, hPolyPtr, eb, hc18] at hcn
    simp only [asW64] at hcn
    have hcs0 : (vs V [roots]).getD 0 0#64 = a1 := eroots
    exact hcn (by decide) (by simp only [mappedWires, hcs0]; exact hRoots)
  have h18N : (w64 18).toNat = 18 := rfl
  have hzRange : ∀ s j, s < 5 → j < 256 →
      7856326 ≤ (polyVal mem (a0 + w64 (aPoly + 1152 * s)) j).toNat ∧
      (polyVal mem (a0 + w64 (aPoly + 1152 * s)) j).toNat < 8904509 := fun s j hs hj => by
    have h1' := (hNtts s (by rw [h18N]; omega)).2 (by rw [h18N]; omega) j hj
    rwa [BitVec.add_assoc, ← w64_add] at h1'
  have hzNorm : zNormOk z = true := by
    unfold zNormOk lCols
    rw [List.all_eq_true]
    intro s hs
    rw [List.mem_range] at hs
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [decide_eq_true_eq]
    exact (zModQ_sub_q _).2.mp (hzRange s j hs hj)
  have hzHat : ∀ s j, s < 5 → j < 256 →
      (polyVal mem (a0 + w64 (aPoly + 1024) + w64 (1152 * s)) j).toNat < nttBound 8 ∧
      (polyVal mem (a0 + w64 (aPoly + 1024) + w64 (1152 * s)) j).toNat % q =
        (ntt (tab fun k => zModQ (z s k))).getD j 0 := fun s j hs hj => by
    have hntt := (hNtts s (by rw [h18N]; omega)).1 (fun k hk => by
      have hrg := hzRange s k hs hk
      rw [BitVec.add_assoc, ← w64_add]; omega) j hj
    have hptr : a0 + w64 aPoly + w64 (1152 * s) + 1024#64 = a0 + w64 (aPoly + 1024) + w64 (1152 * s) := by
      simp only [show (1024#64 : Word) = w64 1024 from rfl, BitVec.add_assoc, ← w64_add]
      apply congrArg (fun n => a0 + w64 n); omega
    rw [hptr] at hntt
    refine ⟨hntt.1, hntt.2.trans ?_⟩
    apply ntt_eq_of_mod_q _ _ (fun k hk => ?_) j hj
    rw [tab_getD _ hk, tab_getD _ hk, BitVec.add_assoc, ← w64_add]
    rw [(zModQ_sub_q _).1, Nat.mod_mod]
  have hcHat : ∀ j, j < 256 →
      (polyVal mem (a0 + w64 (aPoly + 1024) + w64 (1152 * 5)) j).toNat < nttBound 8 ∧
      (polyVal mem (a0 + w64 (aPoly + 1024) + w64 (1152 * 5)) j).toNat % q =
        (ntt cPoly).getD j 0 := fun j hj => by
    have hntt := (hNtts 5 (by decide)).1 (fun k hk => by
      rw [BitVec.add_assoc, ← w64_add]
      change (polyVal mem (a0 + w64 (aPoly + 5760)) k).toNat < 16793600
      rw [hcPolyEq k hk]
      simp only [cPoly, maskPoly, tab_getD _ hk, q]
      split <;> first | decide | (split <;> decide)) j hj
    have hptr : a0 + w64 aPoly + w64 (1152 * 5) + 1024#64 = a0 + w64 (aPoly + 1024) + w64 (1152 * 5) := by
      simp only [show (1024#64 : Word) = w64 1024 from rfl, BitVec.add_assoc, ← w64_add]
    rw [hptr] at hntt
    refine ⟨hntt.1, hntt.2.trans ?_⟩
    apply ntt_eq_of_mod_q _ _ (fun k hk => ?_) j hj
    rw [tab_getD _ hk, BitVec.add_assoc, ← w64_add]
    change (polyVal mem (a0 + w64 (aPoly + 5760)) k).toNat % q = _
    rw [hcPolyEq k hk]
  -- 6. Rows 0..5: unpack, hint, w1, mult, hint weight
  have hRowRes := by
    have hcr := hcallRow rfl rfl
    have hr14 : (cRow).toNat = 14 := rfl
    rw [hkr, hr14, h₁₄, hkPtr, eb, hsix] at hcr
    dsimp only at hcr
    have hcr := hcr (by decide) (by decide)
    simp only [vs, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      htPtr, hhpPtr, hgPtr, hw'Ptr, haPtr, hzhPtr, h0, eb, asW64, show (w64 6).toNat = 6 from rfl] at hcr
    exact hcr
  obtain ⟨hRows, hnHintsEq⟩ := hRowRes
  have hHintWt : hintWeight h ≤ omega := by
    have hsumLe := hintWeight_le_1536 h
    have hsumEq : (sumRange 6 fun r => sumRange 256 fun j =>
        if (polyVal mem (a0 + w64 aHints + w64 (128 * r)) j).getLsbD 0 then 1 else 0) = hintWeight h := by
      unfold hintWeight kRows
      apply Dsig.Emit.MlDsa.ByteBridge.sumRange_congr
      intro r _
      apply Dsig.Emit.MlDsa.ByteBridge.sumRange_congr
      intro j _
      simp only [h, BitVec.add_assoc, ← w64_add]
    rw [hsumEq, show w64 0 = 0#64 from rfl, BitVec.zero_add] at hnHintsEq
    rw [hmost, hnHintsEq, w64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at hltHints
    have h56 : (56#64 : Word).toNat = 56 := rfl
    rw [h56] at hltHints
    unfold omega; omega
  have hwApproxEq : ∀ r j, r < 6 → j < 256 →
      (polyVal mem (a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 6912#64) j).toNat =
        (wApprox aHat (pkT1 pk) cPoly z r).getD j 0 := by
    intro r j hr hj
    obtain ⟨hUnp, hWBounds, _, hMult⟩ := hRows r hr
    have ht1Eq : ∀ k, k < 256 →
        polyVal mem (a0 + w64 (aPoly + 6912) + w64 (1152 * r)) k = w64 (pkT1 pk r k * 8192) := by
      have hptr : a0 + w64 (aKey + 2) + w64 (20 * r) = a0 + w64 (2 + 20 * r) := by
        simp [aKey, BitVec.add_assoc, ← w64_add]
      rw [hptr] at hUnp
      exact unpack_pkT1 hr hUnp
    have htHat : ∀ k, k < 256 →
        (polyVal mem (a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 1024#64) k).toNat < nttBound 8 ∧
        (polyVal mem (a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 1024#64) k).toNat % q =
          (ntt (tab fun m => pkT1 pk r m * 2 ^ dBits % q)).getD k 0 := fun k hk => by
      have hntt := (hNtts (6 + r) (by rw [h18N]; omega)).1 (fun m hm => by
        have hp : a0 + w64 aPoly + w64 (1152 * (6 + r)) = a0 + w64 (aPoly + 6912) + w64 (1152 * r) := by
          simp only [BitVec.add_assoc, ← w64_add]; apply congrArg (fun n => a0 + w64 n); omega
        rw [hp, ht1Eq m hm, w64, BitVec.toNat_ofNat]
        have h1024 := pkT1_lt_1024 pk r m
        rw [Nat.mod_eq_of_lt (show pkT1 pk r m * 8192 < 2^64 by omega)]; omega) k hk
      have hp : a0 + w64 aPoly + w64 (1152 * (6 + r)) = a0 + w64 (aPoly + 6912) + w64 (1152 * r) := by
        simp only [BitVec.add_assoc, ← w64_add]; apply congrArg (fun n => a0 + w64 n); omega
      rw [hp] at hntt
      refine ⟨hntt.1, hntt.2.trans ?_⟩
      apply ntt_eq_of_mod_q _ _ (fun m hm => ?_) k hk
      rw [tab_getD _ hm, tab_getD _ hm, ht1Eq m hm, w64, BitVec.toNat_ofNat]
      have h1024 := pkT1_lt_1024 pk r m
      rw [Nat.mod_eq_of_lt (show pkT1 pk r m * 8192 < 2^64 by omega), Nat.mod_mod]; rfl
    have hwHat : ∀ k, k < 256 →
        (polyVal mem (a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 1024#64 + 6912#64) k).toNat < nttBound 8 ∧
        (polyVal mem (a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 1024#64 + 6912#64) k).toNat % q =
          (ntt (tab fun m => (polyVal mem (a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 6912#64) m).toNat)).getD k 0 := fun k hk => by
      have hp0 : a0 + w64 aPoly + w64 (1152 * (12 + r)) = a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 6912#64 := by
        simp only [show (6912#64 : Word) = w64 6912 from rfl, BitVec.add_assoc, ← w64_add]; apply congrArg (fun n => a0 + w64 n); omega
      have hntt := (hNtts (12 + r) (by rw [h18N]; omega)).1 (fun m hm => by
        rw [hp0]; have := (hWBounds m hm).1; unfold q at this; omega) k hk
      have hp1 : a0 + w64 aPoly + w64 (1152 * (12 + r)) + 1024#64 =
          a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 1024#64 + 6912#64 := by
        simp only [show (6912#64 : Word) = w64 6912 from rfl, show (1024#64 : Word) = w64 1024 from rfl,
          BitVec.add_assoc, ← w64_add]; apply congrArg (fun n => a0 + w64 n); omega
      rw [hp1, hp0] at hntt
      exact hntt
    have hIn : MultInputsOk mem (a0 + w64 aMatrix + w64 (640 * r)) (a0 + w64 (aPoly + 1024))
        (a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 1024#64) := by
      refine ⟨fun s k hs hk => ?_, fun s k hs hk => ?_, fun k hk => (htHat k hk).1, fun k hk => (hwHat k hk).1⟩
      · have hp : a0 + w64 aMatrix + w64 (640 * r) + w64 (128 * s) = a0 + w64 aMatrix + w64 (128 * (5 * r + s)) := by
          simp only [BitVec.add_assoc, ← w64_add]; apply congrArg (fun n => a0 + w64 n); omega
        rw [hp, hAVal r s k hr hs hk]
        exact expandA_lt_q hExpandA r s k hr hs hk
      · by_cases h5 : s = 5
        · subst h5; exact (hcHat k hk).1
        · exact (hzHat s k (by omega) hk).1
    have hCoeff := hMult hIn
    have hnttEq : ∀ k, k < 256 →
        (ntt (tab fun m => (polyVal mem (a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 6912#64) m).toNat)).getD k 0 % q =
        (tab (wHatCoeff aHat
          (fun s m => (((Array.range lCols).map fun s' => ntt (tab fun u => zModQ (z s' u))).getD s #[]).getD m 0)
          (fun m => (ntt cPoly).getD m 0)
          (fun m => (ntt (tab fun u => pkT1 pk r u * 2 ^ dBits % q)).getD m 0) r)).getD k 0 % q := by
      intro k hk
      have hmc := hCoeff k hk
      unfold MultCoeffOk at hmc
      rw [← (hwHat k hk).2, Nat.mod_mod, hmc, tab_getD _ hk]
      unfold wHatCoeff
      rw [Nat.mod_mod]
      have hsumMod : sumRange lCols (fun s =>
          (polyVal mem (a0 + w64 aMatrix + w64 (640 * r) + w64 (128 * s)) k).toNat *
          (polyVal mem (a0 + w64 (aPoly + 1024) + w64 (1152 * s)) k).toNat) % q =
          sumRange lCols (fun s => aHat r s k *
            (((Array.range lCols).map fun s' => ntt (tab fun u => zModQ (z s' u))).getD s #[]).getD k 0) % q := by
        have hcongr : ∀ m (f g : Nat → Nat), (∀ s, s < m → f s % q = g s % q) → sumRange m f % q = sumRange m g % q := by
          intro m f g hfg
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [Dsig.Emit.MlDsa.ByteBridge.sumRange_succ, Dsig.Emit.MlDsa.ByteBridge.sumRange_succ,
              Nat.add_mod, ih (fun s hs => hfg s (by omega)), hfg m (by omega), ← Nat.add_mod]
        apply hcongr
        intro s hs
        have hp : a0 + w64 aMatrix + w64 (640 * r) + w64 (128 * s) = a0 + w64 aMatrix + w64 (128 * (5 * r + s)) := by
          simp only [BitVec.add_assoc, ← w64_add]; apply congrArg (fun n => a0 + w64 n); omega
        rw [hp, hAVal r s k hr hs hk, Nat.mul_mod, (hzHat s k hs hk).2]
        have hget : (((Array.range lCols).map fun s' => ntt (tab fun u => zModQ (z s' u))).getD s #[]) =
            ntt (tab fun u => zModQ (z s u)) := by
          exact mapRangePoly_getD _ hs
        rw [hget, Nat.mod_eq_of_lt (expandA_lt_q hExpandA r s k hr hs hk)]
      have hprodMod : (polyVal mem (a0 + w64 (aPoly + 1024) + w64 (1152 * 5)) k).toNat *
          (polyVal mem (a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 1024#64) k).toNat % q =
          (ntt cPoly).getD k 0 * (ntt (tab fun u => pkT1 pk r u * 2 ^ dBits % q)).getD k 0 % q := by
        rw [Nat.mul_mod, (hcHat k hk).2, (htHat k hk).2]
      rw [Nat.add_mod, hsumMod, hprodMod, ← Nat.add_mod]
    have hres := ntt_eq_imp
      (tab fun m => (polyVal mem (a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 6912#64) m).toNat)
      (tab (wHatCoeff aHat
        (fun s m => (((Array.range lCols).map fun s' => ntt (tab fun u => zModQ (z s' u))).getD s #[]).getD m 0)
        (fun m => (ntt cPoly).getD m 0)
        (fun m => (ntt (tab fun u => pkT1 pk r u * 2 ^ dBits % q)).getD m 0) r))
      (fun m hm => by rw [tab_getD _ hm]; exact (hWBounds m hm).1)
      hnttEq j hj
    rw [tab_getD _ hj] at hres
    exact hres
  -- 7. Challenge hash check: shake256 (mu ++ w1Encode w1) 48 == ctilde
  have hctildeEq : shake256 (muOf pk mPrime ++ w1Encode fun r j => ((w1Of aHat (pkT1 pk) cPoly z h).getD r #[]).getD j 0) ctildeBytes = ctilde := by
    have hcs2 := hcallS2 rfl rfl
    have hr1 : (cSponge).toNat = 1 := rfl
    rw [hks, hr1, h₁, hwPtr, hc7, eb] at hcs2
    dsimp only at hcs2
    have hrun := hcs2 (by decide)
    have hlist : vs V (List.replicate 25 zero ++ [zero, yes, o₂]) =
        List.replicate 25 0#64 ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 (aOut + 176)] := by
      simp [vs, h0, hyes, ho₂, eb, w64]
    simp only [mappedWires, hlist] at hrun
    have h25 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 (aOut + 176)]).getD 25 0#64 = 0#64 := rfl
    have h26 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 (aOut + 176)]).getD 26 0#64 = 0xFFFFFFFFFFFFFFFF#64 := rfl
    have h27 : (List.replicate 25 (0#64 : Word) ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, a0 + w64 (aOut + 176)]).getD 27 0#64 = a0 + w64 (aOut + 176) := rfl
    rw [h25, h26, h27] at hrun
    have hrun' : SpongeRuns mem 7 (fun _ => 0#64) (a0 + w64 aW1) false true (a0 + w64 (aOut + 176)) := by
      obtain ⟨st, hst0, hstk⟩ := hrun
      refine ⟨st, fun i hi => (hst0 i hi).trans ?_, hstk⟩
      dsimp only
      rw [getD_append_l (by simp; omega)]; simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ite_true, Option.getD_some]
    have hmuAtW1 : ∀ i, i < 64 → (muOf pk mPrime).getD i 0 = wordByte (wd mem (a0 + w64 aW1) (i / 8)) (i % 8) := fun i hi => by
      rw [hmuEq, arrBytes_getD _ _ _ _ hi]
      have hs := hsameMu (i / 8) (by rw [lmu]; omega) (by rw [lmu']; omega)
      rw [hmu (i / 8) (by omega), hmu' (i / 8) (by omega), eb] at hs
      simp only [ite_true, wd_shift] at hs ⊢
      rw [hs]
    have hw1AtW1 : ∀ r k, r < 6 → k < 128 →
        wordByte (wd mem (a0 + w64 aW1 + 4#64 + w64 (8 * r)) (k / 8)) (k % 8) =
          UInt8.ofNat (((w1Of aHat (pkT1 pk) cPoly z h).getD r #[]).getD (2 * k) 0 +
            16 * ((w1Of aHat (pkT1 pk) cPoly z h).getD r #[]).getD (2 * k + 1) 0) := fun r k hr hk => by
      have hrw := (hRows r hr).2.2.1 k hk
      have hp : a0 + w64 (aW1 + 4) + w64 (8 * r) = a0 + w64 aW1 + 4#64 + w64 (8 * r) := by
        simp only [show (4#64 : Word) = w64 4 from rfl, BitVec.add_assoc, ← w64_add]
      rw [hp] at hrw
      rw [hrw]
      have hw1Get : ∀ j, j < 256 →
          ((w1Of aHat (pkT1 pk) cPoly z h).getD r #[]).getD j 0 =
            useHint ((polyVal mem (a0 + w64 aHints + w64 (128 * r)) j).getLsbD 0)
              (polyVal mem (a0 + w64 (aPoly + 6912) + w64 (1152 * r) + 6912#64) j).toNat := fun j hj => by
        unfold w1Of
        rw [mapRangePoly_getD _ (show r < kRows from hr)]
        change (tab fun j => useHint (h r j) ((wApprox aHat (pkT1 pk) cPoly z r).getD j 0)).getD j 0 = _
        rw [tab_getD _ hj, ← hwApproxEq r j hr hj]
        simp only [h, BitVec.add_assoc, ← w64_add]
      rw [hw1Get (2 * k) (by omega), hw1Get (2 * k + 1) (by omega)]
    have hwTail : wd mem (a0 + w64 aW1) 104 = 0x1F#64 ∧
        (∀ k, 1 ≤ k → k < 14 → wd mem (a0 + w64 aW1) (104 + k) = 0#64) ∧
        wd mem (a0 + w64 aW1) 118 = 0x8000000000000000#64 := by
      have hget : ∀ idx, idx < 15 → wd mem (a0 + w64 aW1) (104 + idx) =
          (vs V (pad :: (List.replicate 13 zero ++ [stop]))).getD idx 0#64 := fun idx hidx => by
        have hs := hsameTail' idx (by simp [ltail']; omega) (by simp; omega)
        rw [vs_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx,
          ← List.getD_eq_getElem?_getD, htail' idx (by omega), eb] at hs
        rw [wd_shift]
        simpa only [ite_true, show 2 * (aW1 + 52) + idx = 2 * aW1 + (104 + idx) by omega] using hs
      have hlist : vs V (pad :: (List.replicate 13 zero ++ [stop])) =
          0x1F#64 :: (List.replicate 13 0#64 ++ [0x8000000000000000#64]) := by
        simp [vs, hpad, h0, hstop]
      refine ⟨by rw [hget 0 (by decide), hlist]; rfl, fun k hk1 hk14 => ?_,
        by rw [hget 14 (by decide), hlist]; rfl⟩
      rw [hget k (by omega), hlist]
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
             k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl <;> rfl
    have hmuLen : (muOf pk mPrime).length = 64 := by rw [hmuEq, arrBytes_length]
    have hw1Len : (w1Encode fun r j => ((w1Of aHat (pkT1 pk) cPoly z h).getD r #[]).getD j 0).length = 768 := by
      simp [w1Encode, kRows]
    have hres := (spongeRuns_shake256_absorb (by decide) hrun'
      (muOf pk mPrime ++ w1Encode fun r j => ((w1Of aHat (pkT1 pk) cPoly z h).getD r #[]).getD j 0)
      (by rw [List.length_append, hmuLen, hw1Len])
      (w1_pad_bytes mem (a0 + w64 aW1) (muOf pk mPrime)
        (fun r j => ((w1Of aHat (pkT1 pk) cPoly z h).getD r #[]).getD j 0)
        hmuLen hmuAtW1 hw1AtW1 hwTail.1 hwTail.2.1 hwTail.2.2)).2
      ctildeBytes (by decide)
    rw [BitVec.add_assoc, ← w64_add] at hres
    rw [hres]
    apply List.ext_getElem (by simp [ctilde, arrBytes_length, ctildeBytes])
    intro i hi1 hi2
    have hi48 : i < 48 := by simpa [arrBytes_length, ctildeBytes] using hi1
    simp only [ctilde, arrBytes, List.getElem_map, List.getElem_range]
    have hs := hsameCt (i / 8) (by rw [lhW]; omega) (by rw [lct]; omega)
    rw [hhW (i / 8) (by omega), hct (i / 8) (by omega), eb] at hs
    simp only [ite_true, wd_shift] at hs ⊢
    rw [show aOut + 176 + 11 * (7 - 1) = aOut + 242 by decide, hs]
  -- 8. Conclude mldsa65Decoded and opened
  have hDec : mldsa65Decoded pk (signedBytes d) σ := by
    refine ⟨arrBytes_length mem a0 1952, aHat, hExpandA, ?_⟩
    unfold verifyDecoded
    rw [hBallRes.2]
    simp only [σ, hzNorm, hHintWt, decide_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
    exact ⟨arrBytes_length mem (a0 + w64 aHash) 48, hctildeEq⟩
  refine ⟨pk, σ, rfl, rfl, hdevEq, hDec, ?_⟩
  exact opened_iff.2 ⟨pk, σ.encode, rfl, hDec.1, rfl, mldsa65_sigEncode hDec⟩

#assert_std_axioms bwp_joinW zModQ_sub_q tooth_z_strict_endpoints sigC_opens sig_region

end PanZk.Zkvm.MlDsaBook
