import PanZk.Passkey.GlueSoundFacts

/-! # Soundness of the passkey glue

`glue_sound`: if the passkey program (`Shape.program`), run in its source semantics with the
coprocessor calls answered by `calls` (SHA-256 for calls 0–2, and answers `p256Ok`, `jsonOk` for
calls 3 and 4 that imply what their coprocessors' theorems say), ends with `result = 0`, then the
assertion `extract sh mem` read from its memory, with some signature, verifies: `Relation st`.

It holds for every shape whose prefix length is the statement's and below the clientDataJSON
length, every base address the prover may choose and every memory of `cellsUsed` cells. The
proof is in `GlueSoundSem` (one step), `GlueSoundRun` (the run), `GlueSoundBytes` and
`GlueSoundChecks` (`mismatch = 0` as bytes) and `GlueSoundFacts` (the extracted assertion). -/

namespace PanZk.Passkey.GlueSound

open PanZk.Pancake PanZk.Compile PanZk.Zkvm
open Dsig.Emit.P256 (ecdsaP256Verify)

set_option autoImplicit false

/-! ## Flags and counter -/

theorem and_two_pow_ne (b j : Nat) (hb : b < 256) (hj : j < 8) :
    ((UInt8.ofNat b &&& UInt8.ofNat (2 ^ j)) != 0) = b.testBit j := by
  have hp : 2 ^ j < 256 := by
    have : 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    have : (2 : Nat) ^ 7 = 128 := rfl
    omega
  have ht : (UInt8.ofNat b &&& UInt8.ofNat (2 ^ j)).toNat = b &&& 2 ^ j := by
    rw [UInt8.toNat_and, UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hp]
  cases hbt : b.testBit j
  · have h0 : b &&& 2 ^ j = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hij : j = i
      · subst hij; simp [hbt]
      · simp [hij]
    have : UInt8.ofNat b &&& UInt8.ofNat (2 ^ j) = 0 := UInt8.toNat_inj.mp (by rw [ht, h0]; rfl)
    rw [this]
    rfl
  · have h1 : (b &&& 2 ^ j).testBit j = true := by
      rw [Nat.testBit_and, hbt, Nat.testBit_two_pow_self]; rfl
    have := Nat.ge_two_pow_of_testBit h1
    have hpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
    have : UInt8.ofNat b &&& UInt8.ofNat (2 ^ j) ≠ 0 := by
      intro h
      have := congrArg UInt8.toNat h
      rw [ht] at this
      simp at this
      omega
    simpa using this

theorem hasFlag_ad (sh : Shape) (mem : List Word) (hmem : mem.length = sh.cellsUsed) (f : UInt8)
    (j : Nat) (hf : f = UInt8.ofNat (2 ^ j)) (hj : j < 8) :
    hasFlag (extract sh mem).authData f = (byteN (mem.getD 4 0) 0).testBit j := by
  rw [hasFlag, flags, getD_ad sh mem hmem 32 (by omega), hf]
  exact and_two_pow_ne _ j (byteN_lt _ _) hj

theorem signCount_ad (sh : Shape) (mem : List Word) (hmem : mem.length = sh.cellsUsed) :
    signCount (extract sh mem).authData = (countW (mem.getD 4 0)).toNat := by
  have hl : ((extract sh mem).authData.drop 33).take 4 =
      [UInt8.ofNat (byteN (mem.getD 4 0) 1), UInt8.ofNat (byteN (mem.getD 4 0) 2),
        UInt8.ofNat (byteN (mem.getD 4 0) 3), UInt8.ofNat (byteN (mem.getD 4 0) 4)] := by
    apply ext_getD _ _ 0 (by simp [length_ad sh mem hmem])
    intro t ht
    simp only [List.length_take, List.length_drop, length_ad sh mem hmem] at ht
    rw [getD_take_lt _ _ _ _ (by omega), getD_drop, getD_ad sh mem hmem _ (by omega)]
    obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    all_goals rfl
  rw [signCount, hl, toNat_countW]
  simp only [beNat, List.foldl, UInt8.toNat_ofNat']
  have l1 := byteN_lt (mem.getD 4 0) 1; have l2 := byteN_lt (mem.getD 4 0) 2
  have l3 := byteN_lt (mem.getD 4 0) 3; have l4 := byteN_lt (mem.getD 4 0) 4
  simp only [Nat.reducePow]
  rw [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2, Nat.mod_eq_of_lt l3, Nat.mod_eq_of_lt l4]
  omega

/-! ## The signed message -/

theorem byteN_hashW (sh : Shape) (mem : List Word) (k j : Nat) (hj : j < 8) :
    UInt8.ofNat (byteN ((hashW sh mem).getD k 0) j) = (sha256 (cdjBytes sh mem)).getD (8 * k + j) 0 := by
  rw [hashW, byteN_bytesWords _ _ _ hj, UInt8.ofNat_toNat]

theorem msg_eq (sh : Shape) (mem : List Word) (hmem : mem.length = sh.cellsUsed) :
    (wordsBytes (mem.take 4 ++ msgW sh mem)).take 69 = signedMessage (extract sh mem) := by
  have hm4 : (mem.take 4).length = 4 := by
    simp only [List.length_take, Shape.cellsUsed] at hmem ⊢; omega
  have hmw : (msgW sh mem).length = 5 := by simp [msgW]
  have hsl := length_sha256 (cdjBytes sh mem)
  apply ext_getD _ _ 0 (by
    simp only [signedMessage, List.length_take, length_wordsBytes, List.length_append, hm4, hmw,
      length_ad sh mem hmem, length_sha256]; omega)
  intro t ht
  simp only [List.length_take, length_wordsBytes, List.length_append, hm4, hmw] at ht
  rw [getD_take_lt _ _ _ _ (by omega), getD_wordsBytes, signedMessage]
  by_cases h32 : t < 32
  · rw [getD_append_lt _ _ _ _ (by omega), getD_take_lt _ _ _ _ (by omega),
      getD_append_lt _ _ _ _ (by rw [length_ad sh mem hmem]; omega), getD_ad sh mem hmem t (by omega)]
  · rw [getD_append_ge _ _ _ _ (by omega), hm4]
    obtain ⟨i, hi, hw⟩ : ∃ i, i < 5 ∧ t / 8 = 4 + i := ⟨t / 8 - 4, by omega, by omega⟩
    have hj := Nat.mod_lt t (show 8 > 0 by omega)
    rw [hw, show 4 + i - 4 = i by omega, getD_msgW sh mem i hi]
    have hR : 37 ≤ t →
        ((extract sh mem).authData ++ sha256 (extract sh mem).clientDataJSON).getD t 0 =
          (sha256 (cdjBytes sh mem)).getD (t - 37) 0 := by
      intro h37
      rw [getD_append_ge _ _ _ _ (by rw [length_ad sh mem hmem]; omega), length_ad sh mem hmem]
      rfl
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    · rw [byteN_msgVal0 _ _ _ _ _ _ hj]
      split
      · rw [getD_append_lt _ _ _ _ (by rw [length_ad sh mem hmem]; omega),
          getD_ad sh mem hmem t (by omega), hw]
      · rw [byteN_hashW _ _ _ _ (by omega), hR (by omega)]; congr 1; omega
    · rw [msgVal, byteN_msgMid _ _ _ hj]
      split
      · rw [byteN_hashW _ _ _ _ (by omega), hR (by omega)]; congr 1; omega
      · rw [byteN_hashW _ _ _ _ (by omega), hR (by omega)]; congr 1; omega
    · rw [msgVal, byteN_msgMid _ _ _ hj]
      split
      · rw [byteN_hashW _ _ _ _ (by omega), hR (by omega)]; congr 1; omega
      · rw [byteN_hashW _ _ _ _ (by omega), hR (by omega)]; congr 1; omega
    · rw [msgVal, byteN_msgMid _ _ _ hj]
      split
      · rw [byteN_hashW _ _ _ _ (by omega), hR (by omega)]; congr 1; omega
      · rw [byteN_hashW _ _ _ _ (by omega), hR (by omega)]; congr 1; omega
    · change UInt8.ofNat (byteN ((hashW sh mem).getD 3 0 >>> 24) (t % 8)) = _
      rw [byteN_msgLast _ _ hj]
      rw [ite_t (show t % 8 < 5 by omega)]
      rw [byteN_hashW _ _ _ _ (by omega)]
      rw [hR (by omega)]; congr 1; omega

theorem getElem?_eq_getD {α : Type} (l : List α) (t : Nat) (d : α) (h : t < l.length) :
    l[t]? = some (l.getD t d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem ofNat_ne_zero (b : Nat) (hb : b < 256) (h : b ≠ 0) : UInt8.ofNat b ≠ 0 := by
  intro h'
  have := congrArg UInt8.toNat h'
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb] at this
  exact h this

theorem xor_one_eq_zero {a : Word} (h : a ^^^ 1 = 0) : a = 1 := BitVec.xor_eq_zero_iff.mp h

theorem testBit_of_flagBit_one (a : Word) (j : Nat) (hj : j < 8) (h : flagBit a j = 1) :
    (byteN a 0).testBit j = true := by
  rw [flagBit_eq a j hj] at h
  cases hb : (byteN a 0).testBit j
  · rw [hb] at h; exact absurd h (by decide)
  · rfl

theorem testBit_of_flagBit_zero (a : Word) (j : Nat) (hj : j < 8) (h : flagBit a j = 0) :
    (byteN a 0).testBit j = false := by
  rw [flagBit_eq a j hj] at h
  cases hb : (byteN a 0).testBit j
  · rfl
  · rw [hb] at h; exact absurd h (by decide)

/-! ## The theorem -/

/-- **Soundness of the passkey glue.** If the program, run in the source semantics on a memory of
`cellsUsed` cells from an aligned `base`, with the public input variables of `st`, ends normally
with `result = 0`, and the two answering coprocessors are sound, then the assertion read from the
memory verifies with some signature. -/
theorem glue_sound (sh : Shape) (st : Statement) (base : Word) (mem : List Word) (s : MSt)
    (resp : List Word) (k : Nat) (p256Ok : List UInt8 → List UInt8 → Bool) (jsonOk : List UInt8 → Bool)
    (hpre : sh.prefixLen = (limitedExpected st.challenge st.originCps).length)
    (hlt : sh.prefixLen < sh.cdjLen) (hlens : st.rpId.length < 2 ^ 61 ∧ sh.cdjLen < 2 ^ 61)
    (hmem : mem.length = sh.cellsUsed)
    (hbase : base.toNat % (8 * 2 ^ k) = 0) (hk : sh.cellsUsed ≤ 2 ^ k)
    (hfit : base.toNat + 8 * 2 ^ k ≤ 2 ^ 64)
    (hvars : s.vars = inputVars sh st base resp) (hresp : resp.length = sh.nResp) (hsm : s.mem = mem)
    (hp256 : ∀ cose e, p256Ok cose e = true →
      ∃ q r sg, es256Key cose = some q ∧ ecdsaP256Verify q (beNat e) r sg = true)
    (hjson : ∀ cdj, jsonOk cdj = true → cdj.getLast? ≠ some 0 →
      limitedVerify cdj st.challenge st.originCps = true → clientDataOk cdj st.challenge st.originCps = true)
    (hrun : (execAll (calls sh p256Ok jsonOk) { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
        sh.program s).ok = true ∧
      (execAll (calls sh p256Ok jsonOk) { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
        sh.program s).vars.getD Shape.vResult 1 = 0) :
    ∃ r sg, verifies st { extract sh mem with sigR := r, sigS := sg } = true := by
  -- the run
  have al := aligned_of base sh.cellsUsed k hbase hk hfit
  have hvl : s.vars.length = sh.nvars := by
    rw [hvars, length_inputVars, hresp]; rfl
  have hml : s.mem.length = sh.cellsUsed := hsm ▸ hmem
  have h0 : V s 0 = base := by simp only [V]; rw [hvars, inputVars_base]
  have hpw : sh.pw ≤ sh.cdjCells := by simp only [Shape.pw, Shape.cdjCells]; omega
  have hcl : 0 < sh.cdjLen := by omega
  obtain ⟨s', hfin, -, hl', hin, hA, hH, hKH, hP, hJ, hCp, hLast⟩ :=
    run_spec sh p256Ok jsonOk { nvars := sh.nvars, ncells := sh.cellsUsed, base := base } s hvl hml al h0
      hpw hcl
  have hz : (sh.mismatch.eval { nvars := sh.nvars, ncells := sh.cellsUsed, base := base } s').1 = 0 := by
    have := hrun.2
    rw [hfin] at this
    simp only [Step.exec, Step.src, mexec, ite_true] at this
    rw [getD_set_eq _ _ _ _ _ (by rw [hl', hvl, nvars_eq]; simp only [Shape.vResult]; omega), ite_t rfl] at this
    exact this
  obtain ⟨fR, f0, fUV, fBS, f6, f7, fC, fP, fN, fK, fL, fOP, fOJ⟩ := mismatch_facts sh _ s' hz
  have vIn : ∀ j, j < 12 + sh.pw → V s' j = (inputVars sh st base resp).getD j 0 := by
    intro j hj; rw [hin j hj]; simp only [V]; rw [hvars]
  rw [hsm] at hA hH hKH hP hJ hCp hLast
  have hA4 := hA 4 (by omega)
  rw [hA4] at f0 fUV fBS f6 f7 fC
  -- the answers
  have hpk : p256Ok ((wordsBytes ((keyW sh mem).take 10 ++ eW sh mem)).take 77)
      ((wordsBytes (((keyW sh mem).take 10 ++ eW sh mem).drop 10)).take 32) = true := by
    have h1 := xor_one_eq_zero fOP
    rw [hP, okP] at h1
    split at h1
    · assumption
    · exact absurd h1 (by decide)
  have hjs : jsonOk (cdjBytes sh mem) = true := by
    have h1 := xor_one_eq_zero fOJ
    rw [hJ, okJ] at h1
    split at h1
    · assumption
    · exact absurd h1 (by decide)
  obtain ⟨q, r, sg, hq, hsig⟩ := hp256 _ _ hpk
  refine ⟨r, sg, ?_⟩
  have hkl := length_keyW sh mem hmem
  have hcose : (wordsBytes ((keyW sh mem).take 10 ++ eW sh mem)).take 77 =
      (extract sh mem).credentialPublicKey := by
    rw [wordsBytes_append, List.take_append_of_le_length (by
      rw [length_wordsBytes, List.length_take, hkl]; decide), wordsBytes_take, List.take_take]
    rfl
  have he : (wordsBytes (((keyW sh mem).take 10 ++ eW sh mem).drop 10)).take 32 =
      sha256 (signedMessage (extract sh mem)) := by
    rw [List.drop_left' (by rw [List.length_take, hkl]; decide), eW, wordsBytes_bytesWords_32 _
      (length_sha256 _), List.take_of_length_le (by rw [length_sha256]; omega), msg_eq sh mem hmem]
  rw [hcose] at hq
  rw [he] at hsig
  -- the client data
  have hcdj : (extract sh mem).clientDataJSON = cdjBytes sh mem := rfl
  have hcl' := length_cdj sh mem hmem
  have hlast : (cdjBytes sh mem).getLast? ≠ some 0 := by
    rw [← hcdj, List.getLast?_eq_getElem?, hcl', getElem?_eq_getD _ _ 0 (by omega),
      getD_cdj sh mem hmem _ (by omega), ← hLast]
    intro h
    simp only [Option.some.injEq] at h
    have hb : byteW (V s' sh.vLast) ((sh.cdjLen - 1) % 8) ≠ 0 := by
      intro h0'
      rw [h0'] at fL
      exact absurd fL (by decide)
    rw [← toNat_byteW] at h
    exact ofNat_ne_zero _ (by rw [toNat_byteW]; exact byteN_lt _ _)
      (fun h' => hb (BitVec.eq_of_toNat_eq (by rw [h']; rfl))) h
  have hlim : limitedVerify (cdjBytes sh mem) st.challenge st.originCps = true := by
    simp only [limitedVerify, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    rw [← hpre, ← hcdj]
    constructor
    · apply ext_getD _ _ 0 (by rw [List.length_take, hcl', hpre]; omega)
      intro t ht
      rw [List.length_take, hcl'] at ht
      rw [getD_take_lt _ _ _ _ (by omega), getD_cdj sh mem hmem _ (by omega)]
      have hi : t / 8 < sh.pw := by simp only [Shape.pw]; omega
      rw [← hCp (t / 8) hi]
      have fPi := fP (t / 8) hi
      rw [pfxMask_eq] at fPi
      rw [masked_bytes _ _ _ (Nat.min_le_left _ _) fPi (t % 8) (by omega), vIn _ (by simp only [Shape.vP]; omega),
        inputVars_exp sh st base resp _ hi, byteN_wordsN _ _ _ _ hi (by omega),
        show 8 * (t / 8) + t % 8 = t by omega, UInt8.ofNat_toNat]
    · rw [getElem?_eq_getD _ _ 0 (by omega), getD_cdj sh mem hmem _ hlt,
        ← hCp (sh.prefixLen / 8) (by simp only [Shape.pw]; omega), ← toNat_byteW]
      have : byteW (V s' (sh.vCp (sh.prefixLen / 8))) (sh.prefixLen % 8) = 0x7D ∨
          byteW (V s' (sh.vCp (sh.prefixLen / 8))) (sh.prefixLen % 8) = 0x2C := by
        revert fN
        cases h1 : (byteW (V s' (sh.vCp (sh.prefixLen / 8))) (sh.prefixLen % 8) != 0x7D) <;>
          cases h2 : (byteW (V s' (sh.vCp (sh.prefixLen / 8))) (sh.prefixLen % 8) != 0x2C) <;>
          simp_all [boolWord] <;> decide
      rcases this with h | h <;> rw [h] <;> simp
  have hcd := hjson _ hjs hlast hlim
  -- the counter
  have hcnt : counterOk (signCount (extract sh mem).authData) st.storedSignCount.toNat = true := by
    rw [signCount_ad sh mem hmem]
    have hst : V s' Shape.vStored = BitVec.ofNat 64 st.storedSignCount.toNat := by
      rw [vIn _ (by simp only [Shape.vStored]; omega), inputVars_stored]
    have hstn : (V s' Shape.vStored).toNat = st.storedSignCount.toNat := by
      rw [hst, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (by decide))
    rw [← hstn]
    simp only [counterOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    revert fC
    cases h1 : decide ((V s' Shape.vStored).toNat < (countW (mem.getD 4 0)).toNat) <;>
      cases h2 : (countW (mem.getD 4 0) ||| V s' Shape.vStored == 0)
    · intro h; exact absurd h (by decide)
    · intro _
      left
      have := BitVec.or_eq_zero_iff.mp (beq_iff_eq.mp h2)
      rw [this.1, this.2]
      exact ⟨rfl, rfl⟩
    · intro _; right; simpa using h1
    · intro _; right; simpa using h1
  -- the flags
  have hUP : hasFlag (extract sh mem).authData flagUP = true := by
    rw [hasFlag_ad sh mem hmem flagUP 0 rfl (by omega)]
    exact testBit_of_flagBit_one _ 0 (by omega) (xor_one_eq_zero f0)
  have hUV : (!st.requireUV || hasFlag (extract sh mem).authData flagUV) = true := by
    rw [hasFlag_ad sh mem hmem flagUV 2 rfl (by omega)]
    have hu : V s' Shape.vUV = if st.requireUV then 1 else 0 := by
      rw [vIn _ (by simp only [Shape.vUV]; omega), inputVars_uv]
    rw [hu, flagBit_eq _ 2 (by omega)] at fUV
    revert fUV
    cases st.requireUV <;> cases (byteN (mem.getD 4 0) 0).testBit 2 <;> decide
  have hBS : (!hasFlag (extract sh mem).authData flagBS || hasFlag (extract sh mem).authData flagBE) = true := by
    rw [hasFlag_ad sh mem hmem flagBS 4 rfl (by omega), hasFlag_ad sh mem hmem flagBE 3 rfl (by omega)]
    rw [flagBit_eq _ 4 (by omega), flagBit_eq _ 3 (by omega)] at fBS
    revert fBS
    cases (byteN (mem.getD 4 0) 0).testBit 4 <;> cases (byteN (mem.getD 4 0) 0).testBit 3 <;> decide
  have hshape : authDataShapeOk (extract sh mem).authData = true := by
    rw [authDataShapeOk, hasFlag_ad sh mem hmem flagAT 6 rfl (by omega), hasFlag_ad sh mem hmem flagED 7 rfl (by omega),
      testBit_of_flagBit_zero _ 6 (by omega) f6, testBit_of_flagBit_zero _ 7 (by omega) f7, length_ad sh mem hmem]
    rfl
  -- the RP ID hash
  have hrp : rpIdHash (extract sh mem).authData = sha256 st.rpId := by
    apply ext_getD _ _ 0 (by rw [rpIdHash, List.length_take, length_ad sh mem hmem, length_sha256]; rfl)
    intro t ht
    rw [rpIdHash, List.length_take, length_ad sh mem hmem] at ht
    rw [rpIdHash, getD_take_lt _ _ _ _ (by omega), getD_ad sh mem hmem t (by omega),
      ← hA (t / 8) (by omega), fR (t / 8) (by omega), vIn _ (by simp only [Shape.vR]; omega),
      inputVars_rp sh st base resp _ (by omega), byteN_wordsN _ _ _ _ (by omega) (by omega),
      show 8 * (t / 8) + t % 8 = t by omega, UInt8.ofNat_toNat]
  -- the key commitment
  have hkc : sha256 ((extract sh mem).credentialPublicKey ++ (extract sh mem).blind) = st.keyCommitment.toList := by
    have hw : khW sh mem = wordsN st.keyCommitment.toList 4 := by
      apply ext_getD _ _ 0 (by rw [khW, length_bytesWords_sha256, length_wordsN])
      intro i hi
      rw [khW, length_bytesWords_sha256] at hi
      rw [← hKH i hi, fK i hi, vIn _ (by simp only [Shape.vKC]; omega), inputVars_kc sh st base resp _ hi]
    have := congrArg wordsBytes hw
    rw [khW, wordsBytes_bytesWords_32 _ (length_sha256 _), wordsBytes_wordsN_32 _ Vector.length_toList,
      ← cose_blind sh mem hmem] at this
    exact this
  -- assemble
  have hlen : decide (37 ≤ (extract sh mem).authData.length) = true := by
    rw [length_ad sh mem hmem]; rfl
  have hhl : hashLengthsOk st { extract sh mem with sigR := r, sigS := sg } = true := by
    have hk : ((extract sh mem).credentialPublicKey).length = 77 := by
      simp only [extract, List.length_take, length_wordsBytes, length_keyW sh mem hmem]
      rfl
    simp only [hashLengthsOk, signedMessage, List.length_append, length_ad sh mem hmem, length_sha256,
      length_cdj sh mem hmem, hk, length_blind sh mem hmem, hlens.1, hlens.2, decide_true, Bool.true_and]
    decide
  have hbl : ((extract sh mem).blind.length == 32) = true := by rw [length_blind sh mem hmem]; rfl
  rw [← hcdj] at hcd
  have hsm' : signedMessage { extract sh mem with sigR := r, sigS := sg } = signedMessage (extract sh mem) := rfl
  simp only [verifies, hlen, hshape, hhl, hcd, hrp, hUP, hUV, hBS, hcnt, hbl, hkc, hq, beq_self_eq_true,
    Bool.true_and, Bool.and_true, hsm']
  exact hsig

/-- **The relation holds.** -/
theorem glue_relation (sh : Shape) (st : Statement) (base : Word) (mem : List Word) (s : MSt)
    (resp : List Word) (k : Nat) (p256Ok : List UInt8 → List UInt8 → Bool) (jsonOk : List UInt8 → Bool)
    (hpre : sh.prefixLen = (limitedExpected st.challenge st.originCps).length)
    (hlt : sh.prefixLen < sh.cdjLen) (hlens : st.rpId.length < 2 ^ 61 ∧ sh.cdjLen < 2 ^ 61)
    (hmem : mem.length = sh.cellsUsed)
    (hbase : base.toNat % (8 * 2 ^ k) = 0) (hk : sh.cellsUsed ≤ 2 ^ k)
    (hfit : base.toNat + 8 * 2 ^ k ≤ 2 ^ 64)
    (hvars : s.vars = inputVars sh st base resp) (hresp : resp.length = sh.nResp) (hsm : s.mem = mem)
    (hp256 : ∀ cose e, p256Ok cose e = true →
      ∃ q r sg, es256Key cose = some q ∧ ecdsaP256Verify q (beNat e) r sg = true)
    (hjson : ∀ cdj, jsonOk cdj = true → cdj.getLast? ≠ some 0 →
      limitedVerify cdj st.challenge st.originCps = true → clientDataOk cdj st.challenge st.originCps = true)
    (hrun : (execAll (calls sh p256Ok jsonOk) { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
        sh.program s).ok = true ∧
      (execAll (calls sh p256Ok jsonOk) { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
        sh.program s).vars.getD Shape.vResult 1 = 0) :
    Relation st := by
  obtain ⟨r, sg, h⟩ := glue_sound sh st base mem s resp k p256Ok jsonOk hpre hlt hlens hmem hbase hk hfit hvars
    hresp hsm hp256 hjson hrun
  exact ⟨_, h⟩

end PanZk.Passkey.GlueSound
