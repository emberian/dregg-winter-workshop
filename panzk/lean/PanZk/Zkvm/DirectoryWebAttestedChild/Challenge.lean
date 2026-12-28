-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Facts

/-! # The quoted response value is the challenge of the settled statement

Region 30 reads pairs of lowercase hex digits. The entry also compares
both quote bytes and binds the nine payload words to the cell which
the JSON region uses as its expected digest. -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (dgBytes leBytesN d50Bytes framedBytes)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.Zkvm.MlDsaBook (wd wd_shift wordByte arrBytes arrBytes_length w64_add)
open PanZk.WitnessedCall (Bytes ofU8)
set_option autoImplicit false
set_option maxRecDepth 4096

private theorem hex_inverse {a : Nat} (h : hexLower a = true) :
    hexVal a < 16 ∧ hexDigit (hexVal a) = a := by
  simp only [hexLower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨hexVal_lt h, ?_⟩
  unfold hexVal hexDigit
  split <;> split <;> omega

/-- The two bytes at each position of a hex string. -/
private theorem hex_get (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    (hexBytes bs).getD (2*i) 0 = hexDigit (bs[i].toNat / 16) ∧
    (hexBytes bs).getD (2*i+1) 0 = hexDigit (bs[i].toNat % 16) := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i =>
      rw [show 2 * (i + 1) = 2*i+1+1 by omega]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

private theorem hex_length (xs : List UInt8) : (hexBytes xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [hexBytes, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *
    omega

private theorem leWords8 (w : Word) :
    leBytesN 8 w = (List.range 8).map (wordByte w) := by
  apply List.ext_getElem (by simp [leBytesN])
  intro i _ _
  simp only [leBytesN, List.getElem_map, List.getElem_range, wordByte, Nat.shiftRight_eq_div_pow]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', Nat.mod_mod]

/-- The four heap words in the same byte order as the challenge digest. -/
theorem array32 (mem : Heap) (p : Word) :
    arrBytes mem p 32 = dgBytes ⟨wd mem p 0, wd mem p 1, wd mem p 2, wd mem p 3⟩ := by
  simp only [dgBytes, leWords8]
  rfl

variable {mem : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

theorem WebEntryFacts.challenge (f : WebEntryFacts sp H Q mem pre cfg ret v) :
    arrBytes mem 52#64 32 = dgBytes (challengeDigest v.stmt) := by
  obtain ⟨c, hc, he⟩ := f.chal
  have eq : challengeDigest v.stmt = v.blk 26 := by
    rw [hc] at he
    unfold challengeDigest
    simp only [framedBytes, List.flatMap_cons, List.flatMap_nil, DirectoryEditChild.d50Bytes_length,
      List.append_nil, List.append_assoc]
    simpa only [chalBytes, List.append_nil, List.append_assoc] using he
  rw [eq, array32, WebVals.blk, f.hdr _ (by decide), f.hdr _ (by decide),
    f.hdr _ (by decide), f.hdr _ (by decide)]
  rfl

private theorem byte_at {p : Word} {n i : Nat} (hi : i < n) (fit : i < 2^64) :
    (ofU8 (arrBytes mem p n)).getD i 0 = (byteW mem p (w64 i)).toNat := by
  simp [ofU8, arrBytes, List.getD_eq_getElem?_getD, hi, byteW, w64, Nat.mod_eq_of_lt fit]

private theorem quote (f : WebEntryFacts sp H Q mem pre cfg ret v) :
    (byteW mem (w64 cConst) (w64 oQuote)).toNat = 34 := by
  unfold byteW
  rw [← BitVec.zero_add (w64 cConst), wd_shift, f.consts _ (by decide +kernel)]
  decide +kernel

private theorem pair (f : WebEntryFacts sp H Q mem pre cfg ret v) (i : Nat) (hi : i < 32) :
    let buf := ofU8 (arrBytes mem (v.x 81) 66)
    let hex := hexBytes (dgBytes (challengeDigest v.stmt))
    buf.getD (2*i+1) 0 = hex.getD (2*i) 0 ∧
      buf.getD (2*i+2) 0 = hex.getD (2*i+1) 0 := by
  obtain ⟨_, hh⟩ := f.hex
  have h := hh i hi
  simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.zero_add] at h
  have sh : (w64 i <<< 1) = w64 (2*i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [w64, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  rw [sh, show (1#64 : Word) = w64 1 from rfl, show (2#64 : Word) = w64 2 from rfl,
    ← w64_add, ← w64_add] at h
  obtain ⟨a, b, e⟩ := h
  obtain ⟨la, ea⟩ := hex_inverse a
  obtain ⟨lb, eb⟩ := hex_inverse b
  dsimp only
  rw [← f.challenge]
  have hi' : i < (arrBytes mem 52#64 32).length := by simpa [arrBytes_length] using hi
  obtain ⟨a', b'⟩ := hex_get (arrBytes mem 52#64 32) i hi'
  have dig : (arrBytes mem 52#64 32)[i] = byteW mem 52#64 (w64 i) := by
    simp only [arrBytes, List.getElem_map, List.getElem_range, byteW, w64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  rw [byte_at (by omega) (by omega), byte_at (by omega) (by omega), a', b', dig]
  rw [← e, show ∀ a b : Nat, b < 16 → (16*a+b)/16 = a from by intros; omega]
  · rw [show ∀ a b : Nat, b < 16 → (16*a+b)%16 = b from by intros; omega]
    · exact ⟨ea.symm, eb.symm⟩
    · exact lb
  · exact lb

/-- All 66 bytes, including the quotes. -/
theorem WebEntryFacts.quoted (f : WebEntryFacts sp H Q mem pre cfg ret v) :
    ofU8 (arrBytes mem (v.x 81) 66) = challengeRaw v.stmt := by
  let hex := hexBytes (dgBytes (challengeDigest v.stmt))
  have len : hex.length = 64 := by simp [hex, hex_length]
  change _ = 34 :: (hex ++ [34])
  apply List.ext_getElem (by simp [ofU8, arrBytes_length, len])
  intro i h₁ h₂
  have hi : i < 66 := by simpa [ofU8, arrBytes_length] using h₁
  have q := quote f
  have get : ∀ (xs : List Nat) (j : Nat) (hj : j < xs.length), xs[j] = xs.getD j 0 :=
    fun xs j hj => by simp [List.getD_eq_getElem?_getD, hj]
  rw [get _ _ h₁]
  cases i with
  | zero =>
    have e := (f.quoteA.1 0 (by decide)).1
    simp only [List.getD_cons_zero, List.getD_cons_succ, off_zero] at e
    rw [byte_at (by decide) (by decide)]
    exact (congrArg UInt8.toNat e).trans q
  | succ j =>
    rw [List.getElem_cons_succ]
    by_cases hj : j < 64
    · rw [List.getElem_append_left (by omega), get hex j (by omega)]
      have p := pair f (j / 2) (by omega)
      by_cases h : j % 2 = 0
      · simpa only [show 2 * (j / 2) = j by omega] using p.1
      · simpa only [show 2 * (j / 2) + 2 = j + 1 by omega, show 2 * (j / 2) + 1 = j by omega] using p.2
    · have e := (f.quoteB.1 0 (by decide)).1
      simp only [List.getD_cons_zero, List.getD_cons_succ, off_zero] at e
      rw [List.getElem_append_right (by omega)]
      obtain rfl : j = 64 := by omega
      simp only [len, Nat.sub_self, List.getElem_cons_zero]
      rw [byte_at (by decide) (by decide)]
      exact (congrArg UInt8.toNat e).trans q

#assert_std_axioms WebEntryFacts.challenge WebEntryFacts.quoted
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
