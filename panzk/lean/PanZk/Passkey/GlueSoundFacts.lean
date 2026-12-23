import PanZk.Passkey.GlueSoundChecks

/-! # The glue's soundness theorem: the extracted assertion and the input variables

`extract sh mem` reads the assertion (without its signature) from the memory at fixed lengths:
37 bytes of authenticator data from the first five cells, `cdjLen` bytes of clientDataJSON from
the next `cdjCells`, and from the fourteen key cells the 77-byte COSE_Key and the 32-byte blind.
The lemmas here say what each byte of it is, in terms of the cells, and what the public input
variables of `inputVars` hold. -/

namespace PanZk.Passkey.GlueSound

open PanZk.Pancake PanZk.Compile PanZk.Zkvm

set_option autoImplicit false

/-- The assertion the memory holds, without its signature. -/
def extract (sh : Shape) (mem : List Word) : Assertion where
  authData := (wordsBytes (mem.take 5)).take 37
  clientDataJSON := cdjBytes sh mem
  credentialPublicKey := (wordsBytes (keyW sh mem)).take 77
  blind := ((wordsBytes (keyW sh mem)).drop 77).take 32
  sigR := 0
  sigS := 0

section
variable (sh : Shape) (mem : List Word) (hmem : mem.length = sh.cellsUsed)
include hmem

theorem length_ad : (extract sh mem).authData.length = 37 := by
  simp only [extract, List.length_take, length_wordsBytes, Shape.cellsUsed] at hmem ⊢
  omega

omit hmem in
theorem getD_ad (t : Nat) (ht : t < 37) :
    (extract sh mem).authData.getD t 0 = UInt8.ofNat (byteN (mem.getD (t / 8) 0) (t % 8)) := by
  simp only [extract]
  rw [getD_take_lt _ _ _ _ ht, getD_wordsBytes, getD_take_lt _ _ _ _ (by omega)]

theorem length_cdj : (extract sh mem).clientDataJSON.length = sh.cdjLen := by
  simp only [extract, cdjBytes, cdjW, List.length_take, length_wordsBytes, List.length_drop,
    Shape.cellsUsed, Shape.cdjCells] at hmem ⊢
  omega

omit hmem in
theorem getD_cdj (t : Nat) (ht : t < sh.cdjLen) :
    (extract sh mem).clientDataJSON.getD t 0 = UInt8.ofNat (byteN (mem.getD (5 + t / 8) 0) (t % 8)) := by
  simp only [extract, cdjBytes, cdjW]
  rw [getD_take_lt _ _ _ _ ht, getD_wordsBytes, getD_take_lt _ _ _ _ (by simp only [Shape.cdjCells]; omega),
    getD_drop]

theorem length_keyW : (keyW sh mem).length = 14 := by
  simp only [keyW, List.length_take, List.length_drop, Shape.cellsUsed] at hmem ⊢
  omega

theorem length_blind : (extract sh mem).blind.length = 32 := by
  simp only [extract, List.length_take, List.length_drop, length_wordsBytes, length_keyW sh mem hmem]
  omega

omit hmem in
theorem cose_blind : (extract sh mem).credentialPublicKey ++ (extract sh mem).blind =
    (wordsBytes (keyW sh mem)).take 109 := by
  simp only [extract]
  rw [show 109 = 77 + 32 from rfl, List.take_add]

end

/-- The bytes of the first `n` words. -/
theorem wordsBytes_take : ∀ (ws : List Word) (n : Nat), wordsBytes (ws.take n) = (wordsBytes ws).take (8 * n)
  | [], n => by simp [wordsBytes]
  | w :: ws, 0 => by simp [wordsBytes]
  | w :: ws, n + 1 => by
    rw [List.take_succ_cons, wordsBytes_cons, wordsBytes_cons, wordsBytes_take ws n,
      show 8 * (n + 1) = 8 + 8 * n by omega, List.take_append]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
    rw [List.take_of_length_le (l := List.map _ (List.range 8)) (by simp)]

/-! ## The input variables -/

theorem getD_pub (sh : Shape) (st : Statement) (base : Word) (resp : List Word) (j : Nat)
    (hj : j < 12 + sh.pw) :
    (inputVars sh st base resp).getD j 0 =
      ([base] ++ wordsN (sha256 st.rpId) 4 ++ wordsN st.keyCommitment.toList 4 ++
        [BitVec.ofNat 64 st.storedSignCount.toNat, if st.requireUV then 1 else 0, 0] ++
        wordsN (limitedExpected st.challenge st.originCps) sh.pw).getD j 0 := by
  simp only [inputVars]
  rw [List.append_assoc, getD_append_lt _ _ _ _ (by simp [length_wordsN]; omega)]

theorem length_inputVars (sh : Shape) (st : Statement) (base : Word) (resp : List Word) :
    (inputVars sh st base resp).length = sh.firstResp + resp.length := by
  simp only [inputVars, List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    length_wordsN, firstResp_eq]
  omega

theorem inputVars_base (sh : Shape) (st : Statement) (base : Word) (resp : List Word) :
    (inputVars sh st base resp).getD 0 0 = base := by
  rw [getD_pub _ _ _ _ _ (by omega)]
  rfl

theorem inputVars_rp (sh : Shape) (st : Statement) (base : Word) (resp : List Word) (i : Nat) (hi : i < 4) :
    (inputVars sh st base resp).getD (Shape.vR i) 0 = (wordsN (sha256 st.rpId) 4).getD i 0 := by
  rw [getD_pub _ _ _ _ _ (by simp only [Shape.vR]; omega)]
  simp only [Shape.vR]
  rw [getD_append_lt _ _ _ _ (by simp [length_wordsN]; omega),
    getD_append_lt _ _ _ _ (by simp [length_wordsN]; omega),
    getD_append_lt _ _ _ _ (by simp [length_wordsN]; omega),
    getD_append_ge _ _ _ _ (by simp), List.length_singleton, show 1 + i - 1 = i by omega]

theorem inputVars_kc (sh : Shape) (st : Statement) (base : Word) (resp : List Word) (i : Nat) (hi : i < 4) :
    (inputVars sh st base resp).getD (Shape.vKC i) 0 = (wordsN st.keyCommitment.toList 4).getD i 0 := by
  rw [getD_pub _ _ _ _ _ (by simp only [Shape.vKC]; omega)]
  simp only [Shape.vKC]
  rw [getD_append_lt _ _ _ _ (by simp [length_wordsN]; omega),
    getD_append_lt _ _ _ _ (by simp [length_wordsN]; omega),
    getD_append_ge _ _ _ _ (by simp [length_wordsN])]
  simp only [List.length_append, List.length_singleton, length_wordsN]
  rw [show 5 + i - (1 + 4) = i by omega]

theorem inputVars_stored (sh : Shape) (st : Statement) (base : Word) (resp : List Word) :
    (inputVars sh st base resp).getD Shape.vStored 0 = BitVec.ofNat 64 st.storedSignCount.toNat := by
  rw [getD_pub _ _ _ _ _ (by simp only [Shape.vStored]; omega)]
  simp only [Shape.vStored]
  rw [getD_append_lt _ _ _ _ (by simp [length_wordsN]),
    getD_append_ge _ _ _ _ (by simp [length_wordsN])]
  simp [length_wordsN]

theorem inputVars_uv (sh : Shape) (st : Statement) (base : Word) (resp : List Word) :
    (inputVars sh st base resp).getD Shape.vUV 0 = if st.requireUV then 1 else 0 := by
  rw [getD_pub _ _ _ _ _ (by simp only [Shape.vUV]; omega)]
  simp only [Shape.vUV]
  rw [getD_append_lt _ _ _ _ (by simp [length_wordsN]),
    getD_append_ge _ _ _ _ (by simp [length_wordsN])]
  simp [length_wordsN]

theorem inputVars_exp (sh : Shape) (st : Statement) (base : Word) (resp : List Word) (i : Nat)
    (hi : i < sh.pw) :
    (inputVars sh st base resp).getD (Shape.vP i) 0 =
      (wordsN (limitedExpected st.challenge st.originCps) sh.pw).getD i 0 := by
  rw [getD_pub _ _ _ _ _ (by simp only [Shape.vP]; omega)]
  simp only [Shape.vP]
  rw [getD_append_ge _ _ _ _ (by simp [length_wordsN])]
  simp only [List.length_append, List.length_singleton, length_wordsN, List.length_cons, List.length_nil]
  rw [show 12 + i - (1 + 4 + 4 + (0 + 1 + 1 + 1)) = i by omega]

end PanZk.Passkey.GlueSound
