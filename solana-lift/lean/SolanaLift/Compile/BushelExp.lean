import SolanaLift.Compile.Bushel

/-!
# `cellFun`'s expressions and conditions compute `BExp.eval`

The first half of the correspondence between `BushelProg.run` and `evalLcnfFun` of `cellFun`
(`SolanaLift.Compile.BushelSound`): the code `trExp` writes for an expression binds its
temporary to the word `BExp.eval` computes, in a number of steps `expFuel` fixed by the
expression, and the code `trCond` writes for a branch continues with the branch `BBody.run`
and `BushelProg.run` take. Both are stated for any environment of `evalLcnf` that binds the
base register, the scratch address and the memory token (`EnvOK`), and any memory that holds
the slot environment at the slot addresses (`Holds`).
-/

namespace SolanaLift.Compile.Bushel

open PanZk.Bushel PanZk.Pancake PanZk.Compile
open Trjitt.Lcnf Trjitt.Sbpf

set_option autoImplicit false

/-! ## Words as the machine holds them -/

theorem and63_toNat (n : Nat) (hn : n < 64) : (UInt64.ofNat n &&& 63).toNat = n := by
  have h1 : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; omega
  rw [UInt64.toNat_and, h1]
  show n &&& (2 ^ 6 - 1) = n
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

theorem shr_u64 (x : UInt64) (k : Nat) (hk : k < 64) :
    (x >>> (UInt64.ofNat k)).toBitVec = x.toBitVec >>> k := by
  show x.toBitVec >>> ((UInt64.ofNat k).mod 64).toBitVec = _
  rw [BitVec.ushiftRight_eq']
  congr 1
  show ((UInt64.ofNat k) % 64).toNat = k
  rw [UInt64.toNat_mod, UInt64.toNat_ofNat']; simp; omega

theorem shl_u64 (x : UInt64) (k : Nat) (hk : k < 64) :
    (x <<< (UInt64.ofNat k)).toBitVec = x.toBitVec <<< k := by
  show x.toBitVec <<< ((UInt64.ofNat k).mod 64).toBitVec = _
  rw [BitVec.shiftLeft_eq']
  congr 1
  show ((UInt64.ofNat k) % 64).toNat = k
  rw [UInt64.toNat_mod, UInt64.toNat_ofNat']; simp; omega

theorem and63_eq (n : Nat) (hn : n < 64) : (UInt64.ofNat n &&& 63) = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  rw [and63_toNat n hn, UInt64.toNat_ofNat']; omega

theorem shl_bridge (a : BitVec 64) (n : Nat) (hn : n < 64) :
    UInt64.ofBitVec a <<< (UInt64.ofNat n &&& 63) = UInt64.ofBitVec (a <<< n) := by
  rw [and63_eq n hn]
  exact UInt64.eq_of_toBitVec_eq (shl_u64 _ n hn)

theorem shr_bridge (a : BitVec 64) (n : Nat) (hn : n < 64) :
    UInt64.ofBitVec a >>> (UInt64.ofNat n &&& 63) = UInt64.ofBitVec (a >>> n) := by
  rw [and63_eq n hn]
  exact UInt64.eq_of_toBitVec_eq (shr_u64 _ n hn)

theorem msb_and (a : BitVec 64) :
    ((UInt64.ofBitVec a &&& 0x8000000000000000) != 0) = a.msb := by
  have key : (UInt64.ofBitVec a &&& 0x8000000000000000).toBitVec =
      if a.msb then BitVec.twoPow 64 63 else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    show (a &&& BitVec.twoPow 64 63).getLsbD i = _
    rw [BitVec.getLsbD_and, BitVec.getLsbD_twoPow, BitVec.msb_eq_getLsbD_last]
    by_cases h : i = 63
    · subst h; cases a.getLsbD 63 <;> simp
    · cases a.getLsbD (64 - 1) <;> simp [BitVec.getLsbD_twoPow] <;> omega
  cases hm : a.msb
  · have : (UInt64.ofBitVec a &&& 0x8000000000000000) = 0 :=
      UInt64.eq_of_toBitVec_eq (by rw [key, hm]; rfl)
    rw [this]; rfl
  · have : (UInt64.ofBitVec a &&& 0x8000000000000000) ≠ 0 := by
      intro h
      have := congrArg UInt64.toBitVec h
      rw [key, hm] at this
      exact absurd this (by decide)
    simp [this]

theorem asr_bridge (a : BitVec 64) (n : Nat) (hn : n < 64) :
    arsh64 (UInt64.ofBitVec a) (UInt64.ofNat n) = UInt64.ofBitVec (a.sshiftRight n) := by
  apply UInt64.eq_of_toBitVec_eq
  unfold arsh64
  simp only [and63_toNat n hn, msb_and]
  have hs : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; omega
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [UInt64.toBitVec_or, shr_u64 _ _ hn, shl_u64 _ _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_sshiftRight, h.1]
    have hall : (UInt64.toBitVec 18446744073709551615) = BitVec.allOnes 64 := by decide
    rw [hall, BitVec.getLsbD_allOnes]
    by_cases hni : n + i < 64
    · have h1 : i < 64 - n := by omega
      have h2 : ¬ 64 ≤ i := by omega
      simp only [h1, h2, hni, hi, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.true_and, Bool.or_false, ite_true]
    · have h1 : ¬ i < 64 - n := by omega
      have h2 : ¬ 64 ≤ i := by omega
      have h3 : i - (64 - n) < 64 := by omega
      have hge : a.getLsbD (n + i) = false := BitVec.getLsbD_of_ge a _ (by omega)
      simp only [h1, h2, h3, hni, hi, hge, decide_true, decide_false,
        Bool.not_false, Bool.true_and, Bool.false_or, ↓reduceIte]
  · rename_i h
    have hu : (n.toUInt64) = UInt64.ofNat n := rfl
    rw [hu, shr_u64 _ _ hn]
    show a >>> n = a.sshiftRight n
    by_cases hm : a.msb = true
    · have hn0 : n = 0 := by simp [hm] at h; omega
      subst hn0; simp
    · exact (BitVec.sshiftRight_eq_of_msb_false (by simpa using hm)).symm

theorem ror_bridge (a : BitVec 64) (n : Nat) (hn : n < 64) :
    UInt64.ofBitVec a <<< (UInt64.ofNat ((64 - n) % 64) &&& 63) |||
        UInt64.ofBitVec a >>> (UInt64.ofNat n &&& 63) =
      UInt64.ofBitVec (a.rotateRight n) := by
  rw [shl_bridge a _ (Nat.mod_lt _ (by omega)), shr_bridge a n hn]
  apply UInt64.eq_of_toBitVec_eq
  show a <<< ((64 - n) % 64) ||| a >>> n = a.rotateRight n
  rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt hn]
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [Nat.mod_eq_of_lt (by omega : 64 - n < 64), BitVec.or_comm]

theorem boolWord_u64 (x : Bool) : UInt64.ofBitVec (boolWord x) = if x then 1 else 0 := by
  cases x <;> rfl

theorem eq_bridge (a b : BitVec 64) :
    evalJcc64 .eq (UInt64.ofBitVec a) (UInt64.ofBitVec b) = (a == b) := by
  simp only [evalJcc64]
  cases h : a == b
  · simp at h; simp [UInt64.ofBitVec.injEq, h]
  · simp at h; subst h; simp

theorem ne_bridge (a b : BitVec 64) :
    evalJcc64 .ne (UInt64.ofBitVec a) (UInt64.ofBitVec b) = (a != b) := by
  have := eq_bridge a b
  simp only [evalJcc64] at this ⊢
  rw [bne, bne, this]

theorem lt_bridge (a b : BitVec 64) :
    evalJcc64 .lt (UInt64.ofBitVec a) (UInt64.ofBitVec b) = decide (a.toNat < b.toNat) := by
  simp [evalJcc64, UInt64.lt_iff_toNat_lt]

theorem ge_bridge (a b : BitVec 64) :
    evalJcc64 .ge (UInt64.ofBitVec a) (UInt64.ofBitVec b) = !decide (a.toNat < b.toNat) := by
  simp only [evalJcc64, ge_iff_le, UInt64.le_iff_toNat_le]
  rw [← decide_not]
  exact decide_eq_decide.mpr Nat.not_lt.symm

theorem slt_bridge (a b : BitVec 64) :
    evalJcc64 .slt (UInt64.ofBitVec a) (UInt64.ofBitVec b) = a.slt b := by
  simp only [evalJcc64]
  show decide (a.slt b = true) = a.slt b
  simp

theorem sge_bridge (a b : BitVec 64) :
    evalJcc64 .sge (UInt64.ofBitVec a) (UInt64.ofBitVec b) = !(a.slt b) := by
  simp only [evalJcc64]
  show decide (b.sle a = true) = !(a.slt b)
  rw [BitVec.sle_eq_not_slt]; simp

theorem set_bridge (a b : BitVec 64) :
    evalJcc64 .set (UInt64.ofBitVec a) (UInt64.ofBitVec b) = ((a &&& b) != 0) := by
  have := ne_bridge (a &&& b) 0
  simp only [evalJcc64] at this ⊢
  exact this

/-- The comparison primitive `trExp` uses for `c`, on two words. -/
theorem cmp_bridge (a b : BitVec 64) :
    evalPrimOp .cmpEq (UInt64.ofBitVec a) (UInt64.ofBitVec b) =
        some (UInt64.ofBitVec (boolWord (wordCmp .Equal a b))) ∧
    evalPrimOp .cmpNe (UInt64.ofBitVec a) (UInt64.ofBitVec b) =
        some (UInt64.ofBitVec (boolWord (wordCmp .NotEqual a b))) ∧
    evalPrimOp .cmpUlt (UInt64.ofBitVec a) (UInt64.ofBitVec b) =
        some (UInt64.ofBitVec (boolWord (wordCmp .Lower a b))) ∧
    evalPrimOp .cmpUge (UInt64.ofBitVec a) (UInt64.ofBitVec b) =
        some (UInt64.ofBitVec (boolWord (wordCmp .NotLower a b))) ∧
    evalPrimOp .cmpLt (UInt64.ofBitVec a) (UInt64.ofBitVec b) =
        some (UInt64.ofBitVec (boolWord (wordCmp .Less a b))) ∧
    evalPrimOp .cmpGe (UInt64.ofBitVec a) (UInt64.ofBitVec b) =
        some (UInt64.ofBitVec (boolWord (wordCmp .NotLess a b))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [evalPrimOp, boolWord_u64, wordCmp, eq_bridge, ne_bridge, lt_bridge, ge_bridge,
      slt_bridge, sge_bridge]

/-- The branch `trCond` takes on a comparison is the one its value selects. -/
theorem jcc_bridge (cm : Cmp) (a b : BitVec 64) :
    evalJcc64 (jccOf cm).1 (UInt64.ofBitVec a) (UInt64.ofBitVec b) =
      if (jccOf cm).2 then !(wordCmp cm a b) else wordCmp cm a b := by
  cases cm <;> simp only [jccOf, wordCmp, eq_bridge, ne_bridge, lt_bridge, ge_bridge,
    slt_bridge, sge_bridge, set_bridge, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem boolWord_eq_zero (x : Bool) : (boolWord x = 0) = (x = false) := by
  cases x <;> decide

/-! ## Single steps of `evalLcnf` -/

section Steps

variable (f : Nat) (env : LcnfEnv) (jps : LcnfJpEnv)

theorem evalArgU64_var {x : Nat} {v : UInt64} (h : env x = some (.u64 v)) :
    evalArgU64 env (.var x) = some v := by
  simp [evalArgU64, evalArg, h]

theorem evalArgMem_var {x : Nat} {m : GuestMem} (h : env x = some (.memTok m)) :
    evalArgMem env (.var x) = some m := by
  simp [evalArgMem, evalArg, h]

theorem evalArgU64_lit (v : UInt64) : evalArgU64 env (.litU64 v) = some v := rfl

theorem step_letVal (p : Nat) (a : LcnfArg) (v : UInt64) (k : LcnfCode)
    (ha : evalArgU64 env a = some v) :
    evalLcnf (f + 1) env jps (.letVal ⟨p, .many⟩ (.arg a) k) =
      evalLcnf f (env.set p (.u64 v)) jps k := by
  simp only [evalLcnf, ha]

theorem step_prim (p : Nat) (op : LcnfPrimOp) (a b : LcnfArg) (va vb res : UInt64)
    (k : LcnfCode) (ha : evalArgU64 env a = some va) (hb : evalArgU64 env b = some vb)
    (hres : evalPrimOp op va vb = some res) :
    evalLcnf (f + 1) env jps (.letVal ⟨p, .many⟩ (.primOp op a b) k) =
      evalLcnf f (env.set p (.u64 res)) jps k := by
  simp only [evalLcnf, ha, hb, hres]

theorem step_load (r b : Nat) (off : Int16) (k : LcnfCode) (base v : UInt64) (mem : GuestMem)
    (hb : env b = some (.u64 base)) (ht : env vTok = some (.memTok mem))
    (hl : mem.load .b8 (effMemAddr base off) = some v) :
    evalLcnf (f + 1) env jps (.letMemLoad (tmpP r) tokP .b8 (.var b) off tok k) =
      evalLcnf f ((env.set (vTmp r) (.u64 v)).set vTok (.memTok mem)) jps k := by
  simp only [evalLcnf, tmpP, tokP, tok, evalArgU64_var env hb, evalArgMem_var env ht, hl]
  rfl

theorem step_loadW (r b : Nat) (w : MemWidth) (off : Int16) (k : LcnfCode) (base v : UInt64)
    (mem : GuestMem) (hb : env b = some (.u64 base)) (ht : env vTok = some (.memTok mem))
    (hl : mem.load w (effMemAddr base off) = some v) :
    evalLcnf (f + 1) env jps (.letMemLoad (tmpP r) tokP w (.var b) off tok k) =
      evalLcnf f ((env.set (vTmp r) (.u64 v)).set vTok (.memTok mem)) jps k := by
  simp only [evalLcnf, tmpP, tokP, tok, evalArgU64_var env hb, evalArgMem_var env ht, hl]
  rfl

theorem step_store (b : Nat) (off : Int16) (y : LcnfArg) (k : LcnfCode) (base v : UInt64)
    (mem mem' : GuestMem) (hb : env b = some (.u64 base)) (hy : evalArgU64 env y = some v)
    (ht : env vTok = some (.memTok mem)) (hs : mem.store .b8 (effMemAddr base off) v = some mem') :
    evalLcnf (f + 1) env jps (.letMemStore tokP .b8 (.var b) off y tok k) =
      evalLcnf f (env.set vTok (.memTok mem')) jps k := by
  simp only [evalLcnf, tokP, tok, evalArgU64_var env hb, hy, evalArgMem_var env ht, hs]
  rfl

theorem step_if (c : JmpCond) (a b : LcnfArg) (va vb : UInt64) (t e : LcnfCode)
    (ha : evalArgU64 env a = some va) (hb : evalArgU64 env b = some vb) :
    evalLcnf (f + 1) env jps (.ifCond c a b t e) =
      evalLcnf f env jps (if evalJcc64 c va vb then t else e) := by
  simp only [evalLcnf, ha, hb]
  split <;> rfl

end Steps

/-! ## Environments and memories -/

/-- The `evalLcnf` environment binds the base register (the input's address plus `L.mid`) and
    the scratch address. -/
structure Base (L : Layout) (inp : UInt64) (env : LcnfEnv) : Prop where
  base : env vBase = some (.u64 (inp + UInt64.ofNat L.mid))
  stk : env vStk = some (.u64 L.scratch)

def EnvOK (L : Layout) (inp : UInt64) (env : LcnfEnv) (mem : GuestMem) : Prop :=
  Base L inp env ∧ env vTok = some (.memTok mem)

theorem Base.setTmp {L : Layout} {inp : UInt64} {env : LcnfEnv} (h : Base L inp env) (r : Nat)
    (v : LcnfVal) : Base L inp (env.set (vTmp r) v) :=
  ⟨by rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vBase, vTmp]; omega)]; exact h.base,
   by rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vStk, vTmp]; omega)]; exact h.stk⟩

theorem Base.setTok {L : Layout} {inp : UInt64} {env : LcnfEnv} (h : Base L inp env)
    (v : LcnfVal) : Base L inp (env.set vTok v) :=
  ⟨by rw [LcnfEnv.set_ne _ _ _ _ (by simp [vBase, vTok])]; exact h.base,
   by rw [LcnfEnv.set_ne _ _ _ _ (by simp [vStk, vTok])]; exact h.stk⟩

theorem EnvOK.setTmp {L : Layout} {inp : UInt64} {env : LcnfEnv} {mem : GuestMem}
    (h : EnvOK L inp env mem) (r : Nat) (v : LcnfVal) : EnvOK L inp (env.set (vTmp r) v) mem :=
  ⟨h.1.setTmp r v, by rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega)]; exact h.2⟩

theorem EnvOK.setTok {L : Layout} {inp : UInt64} {env : LcnfEnv} (h : Base L inp env)
    (mem : GuestMem) : EnvOK L inp (env.set vTok (.memTok mem)) mem :=
  ⟨h.setTok _, LcnfEnv.set_self _ _ _⟩

/-- The accept flag's index. -/
abbrev flagIx (sg : ProgSig) : Nat := sg.nargs + sg.ncells

/-- The memory holds slot environment `senv` at the slot addresses, and the accept flag reads
    `0`. -/
structure Holds (sg : ProgSig) (L : Layout) (inp : UInt64) (senv : List Word) (mem : GuestMem) :
    Prop where
  load : ∀ i a, i < senv.length → slotAddr sg L inp i = some a →
    mem.load .b8 a = some (UInt64.ofBitVec (senv.getD i 0))
  flag : senv.getD (flagIx sg) 0 = 0

/-! ## Slot addresses -/

theorem loc_zero_iff (sg : ProgSig) (L : Layout) (i : Nat) :
    loc sg L i = .zero ↔ i = flagIx sg := by
  unfold loc flagIx
  by_cases h1 : i < sg.nargs
  · rw [ite_eq_left h1]; simp only [reduceCtorEq, false_iff]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : i < sg.nargs + sg.ncells
    · rw [ite_eq_left h2]; simp only [reduceCtorEq, false_iff]; omega
    · rw [ite_eq_right h2]
      by_cases h3 : i = sg.nargs + sg.ncells
      · rw [ite_eq_left h3]; simp [h3]
      · rw [ite_eq_right h3]; simp only [reduceCtorEq, false_iff]; exact h3

theorem effMemAddr_ofNat' (base : UInt64) (n : Nat) (hn : n < 32768) :
    effMemAddr base (Int16.ofNat n) = base + UInt64.ofNat n := by
  rw [effMemAddr]
  congr 1
  have htoInt : (Int16.ofNat n).toInt = (n : Int) := by
    show (OfNat.ofNat n : Int16).toInt = _
    rw [Int16.toInt_ofNat]
    have hsz : (Int16.size : Nat) = 65536 := rfl
    rw [hsz, Int.bmod_def]
    omega
  rw [htoInt]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [Int64.ofInt]

/-- **The base register reaches the input**: an instruction's offset `L.rel off` from
    `inp + L.mid` is byte `off` of the input, for every input address, in wrapping 64-bit
    arithmetic. -/
theorem effMemAddr_rel (L : Layout) (inp : UInt64) (off : Nat) (h : L.reach off) :
    effMemAddr (inp + UInt64.ofNat L.mid) (L.rel off) = inp + UInt64.ofNat off := by
  have ht : (L.rel off).toInt = (off : Int) - L.mid := by
    unfold Layout.rel
    rw [Int16.toInt_ofInt]
    unfold Layout.reach at h
    have hsz : ((Int16.size : Nat) : Int) = 65536 := rfl
    rw [Int.bmod_def, hsz]
    split <;> omega
  rw [effMemAddr, ht, UInt64.add_assoc]
  congr 1
  have hI : (Int64.toUInt64 (Int64.ofInt ((off : Int) - L.mid))).toNat =
      (((off : Int) - L.mid) % 18446744073709551616).toNat := by
    show (BitVec.ofInt 64 ((off : Int) - L.mid)).toNat = _
    rw [BitVec.toNat_ofInt]; rfl
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, hI, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  omega

/-- Under `Base`, a slot below `n` other than the accept flag is read and written by one
    instruction on a base variable that holds an address from which the instruction's offset is
    the slot's address. -/
theorem slot_base (sg : ProgSig) (L : Layout) (inp : UInt64) (env : LcnfEnv) (n i : Nat)
    (hfit : L.fits sg n) (hi : i < n) (hB : Base L inp env) (hf : i ≠ flagIx sg) :
    ∃ b o base, env b = some (.u64 base) ∧
      slotAddr sg L inp i = some (effMemAddr base o) ∧
      (∀ r k, loadSlot sg L i r k = .letMemLoad (tmpP r) tokP .b8 (.var b) o tok k) ∧
      (∀ y k, storeSlot sg L i y k = .letMemStore tokP .b8 (.var b) o y tok k) := by
  obtain ⟨h1, h2, h3⟩ := hfit
  cases h : loc sg L i with
  | zero => exact absurd ((loc_zero_iff sg L i).mp h) hf
  | input off =>
    have hr : L.reach off := by
      unfold loc at h
      by_cases ha : i < sg.nargs
      · rw [ite_eq_left ha] at h; cases h; exact h1 i ha
      · rw [ite_eq_right ha] at h
        by_cases hc : i < sg.nargs + sg.ncells
        · rw [ite_eq_left hc] at h; cases h; exact h2 _ (by omega)
        · rw [ite_eq_right hc] at h; split at h <;> cases h
    refine ⟨vBase, L.rel off, _, hB.base, ?_, fun r k => by simp only [loadSlot, h],
      fun y k => by simp only [storeSlot, h]⟩
    simp only [slotAddr, h, effMemAddr_rel L inp off hr]
  | scratch off =>
    have hs : off < 32768 := by
      unfold loc at h
      by_cases ha : i < sg.nargs
      · rw [ite_eq_left ha] at h; cases h
      · rw [ite_eq_right ha] at h
        by_cases hc : i < sg.nargs + sg.ncells
        · rw [ite_eq_left hc] at h; cases h
        · rw [ite_eq_right hc] at h
          by_cases hz : i = sg.nargs + sg.ncells
          · rw [ite_eq_left hz] at h; cases h
          · rw [ite_eq_right hz] at h
            cases h
            have : 8 * (i - (sg.nargs + sg.ncells + 1)) < 8 * (n - (sg.nargs + sg.ncells + 1)) := by
              omega
            omega
    refine ⟨vStk, Int16.ofNat off, _, hB.stk, ?_, fun r k => by simp only [loadSlot, h],
      fun y k => by simp only [storeSlot, h]⟩
    simp only [slotAddr, h, effMemAddr_ofNat' _ _ hs]

/-! ## Expressions -/

/-- The value of an immediate operand. -/
theorem atom_val (sg : ProgSig) (senv : List Word) (hflag : senv.getD (flagIx sg) 0 = 0)
    (b : BExp) (y : LcnfArg) (h : atom? sg b = some y) (env : LcnfEnv) :
    evalArgU64 env y = some (UInt64.ofBitVec (b.eval senv)) := by
  cases b with
  | const w => simp only [atom?, Option.some.injEq] at h; subst h; rfl
  | var i =>
    simp only [atom?] at h
    split at h
    · rename_i hi
      simp only [Option.some.injEq] at h
      subst h
      simp only [BExp.eval]
      rw [hi, hflag]
      rfl
    · cases h
  | _ => cases h

/-- Steps of the code `trExp` writes for an operand on the right. -/
def rhsFuel' (expFuel : BExp → Nat) (sg : ProgSig) (b : BExp) : Nat :=
  match atom? sg b with
  | some _ => 0
  | none => expFuel b

/-- Steps of the code `trExp` writes for an expression. -/
def expFuel (sg : ProgSig) : BExp → Nat
  | .const _ => 1
  | .var _ => 1
  | .op _ a b => expFuel sg a + (match atom? sg b with | some _ => 0 | none => expFuel sg b) + 1
  | .mul a b => expFuel sg a + (match atom? sg b with | some _ => 0 | none => expFuel sg b) + 1
  | .cmp c a b => expFuel sg a + (match atom? sg b with | some _ => 0 | none => expFuel sg b) +
      (match c with | .Test => 2 | .NotTest => 2 | _ => 1)
  | .shift s a _ => expFuel sg a + (match s with | .Ror => 3 | _ => 1)

/-- Steps of the code `trExp` writes for an operand on the right. -/
def rhsFuel (sg : ProgSig) (b : BExp) : Nat := rhsFuel' (expFuel sg) sg b

/-- Steps of the code `trCond` writes for a condition, up to the branch. -/
def condFuel (sg : ProgSig) : BExp → Nat
  | .cmp _ a b => expFuel sg a + rhsFuel sg b + 1
  | c => expFuel sg c + 1

/-- What the code of an expression leaves: temporary `r` holds `v`, the temporaries below it
    and the bases are as they were, and memory is unchanged. -/
def Bound (L : Layout) (inp : UInt64) (mem : GuestMem) (env env' : LcnfEnv) (r : Nat)
    (v : UInt64) : Prop :=
  EnvOK L inp env' mem ∧ env' (vTmp r) = some (.u64 v) ∧
    ∀ x, x < vTmp r → x ≠ vTok → env' x = env x

section Exp

variable {sg : ProgSig} {L : Layout} {inp : UInt64} {n : Nat} (hfit : L.fits sg n)
  {senv : List Word} {mem : GuestMem} (hH : Holds sg L inp senv mem) (hn : senv.length ≤ n)
include hfit hH hn

theorem loadSlot_eval (i : Nat) (hi : i < senv.length) (r : Nat) (env : LcnfEnv)
    (hE : EnvOK L inp env mem) :
    ∃ env', Bound L inp mem env env' r (UInt64.ofBitVec (senv.getD i 0)) ∧
      ∀ k f jps, evalLcnf (f + 1) env jps (loadSlot sg L i r k) = evalLcnf f env' jps k := by
  by_cases hfl : i = flagIx sg
  · have hz : loc sg L i = .zero := (loc_zero_iff sg L i).mpr hfl
    have hv : UInt64.ofBitVec (senv.getD i 0) = 0 := by rw [hfl, hH.flag]; rfl
    rw [hv]
    refine ⟨env.set (vTmp r) (.u64 0), ⟨hE.setTmp r _, LcnfEnv.set_self _ _ _, ?_⟩, ?_⟩
    · intro x hx _
      exact LcnfEnv.set_ne _ _ _ _ (by omega)
    · intro k f jps
      simp only [loadSlot, hz]
      exact step_letVal f env jps (vTmp r) _ 0 k rfl
  · obtain ⟨b, o, base, hb, haddr, hload, -⟩ := slot_base sg L inp env n i hfit (by omega) hE.1 hfl
    have hl := hH.load i _ hi haddr
    refine ⟨(env.set (vTmp r) (.u64 (UInt64.ofBitVec (senv.getD i 0)))).set vTok (.memTok mem),
      ⟨⟨(hE.1.setTmp r _).setTok _, LcnfEnv.set_self _ _ _⟩, ?_, ?_⟩, ?_⟩
    · rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTok, vTmp]; omega), LcnfEnv.set_self]
    · intro x hx hxt
      rw [LcnfEnv.set_ne _ _ _ _ hxt, LcnfEnv.set_ne _ _ _ _ (by omega)]
    · intro k f jps
      rw [hload]
      exact step_load f env jps r b _ k base _ mem hb hE.2 hl

/-- The code of `e` binds temporary `r` to its value, from any environment. -/
def ExpOK (sg : ProgSig) (L : Layout) (inp : UInt64) (senv : List Word) (mem : GuestMem)
    (e : BExp) : Prop :=
  ∀ (r : Nat) (env : LcnfEnv), EnvOK L inp env mem →
    ∃ env', Bound L inp mem env env' r (UInt64.ofBitVec (e.eval senv)) ∧
      ∀ k f jps, evalLcnf (f + expFuel sg e) env jps (trExp sg L e r k) = evalLcnf f env' jps k

omit hfit hn in
/-- Both operands of a binary expression: temporary `r` holds the left one, and the right
    one is an immediate or temporary `r + 1`. -/
theorem binary_eval (a b : BExp) (IHa : ExpOK sg L inp senv mem a)
    (IHb : ExpOK sg L inp senv mem b) (r : Nat) (env : LcnfEnv) (hE : EnvOK L inp env mem) :
    ∃ env2 y, Bound L inp mem env env2 r (UInt64.ofBitVec (a.eval senv)) ∧
      evalArgU64 env2 y = some (UInt64.ofBitVec (b.eval senv)) ∧
      ∀ (use : LcnfArg → LcnfCode) f jps,
        evalLcnf (f + (expFuel sg a + rhsFuel sg b)) env jps
            (trExp sg L a r (withRhs sg b r (trExp sg L b (r + 1)) use)) =
          evalLcnf f env2 jps (use y) := by
  obtain ⟨env1, hB1, hrun1⟩ := IHa r env hE
  cases hat : atom? sg b with
  | some y =>
    refine ⟨env1, y, hB1, atom_val sg senv hH.flag b y hat env1, ?_⟩
    intro use f jps
    have hz : rhsFuel sg b = 0 := by simp only [rhsFuel, rhsFuel', hat]
    rw [hz, Nat.add_zero, hrun1]
    simp only [withRhs, hat]
  | none =>
    obtain ⟨env2, hB2, hrun2⟩ := IHb (r + 1) env1 hB1.1
    refine ⟨env2, tmp (r + 1), ⟨hB2.1, ?_, ?_⟩, evalArgU64_var env2 hB2.2.1, ?_⟩
    · rw [hB2.2.2 _ (by simp only [vTmp]; omega) (by simp only [vTmp, vTok]; omega)]; exact hB1.2.1
    · intro x hx hxt
      rw [hB2.2.2 x (by simp only [vTmp] at hx ⊢; omega) hxt]; exact hB1.2.2 x hx hxt
    · intro use f jps
      have hz : rhsFuel sg b = expFuel sg b := by simp only [rhsFuel, rhsFuel', hat]
      rw [hz, show f + (expFuel sg a + expFuel sg b) = (f + expFuel sg b) + expFuel sg a
        from by omega, hrun1]
      simp only [withRhs, hat]
      exact hrun2 _ f jps

omit hfit hn in
/-- A binary expression whose code ends in one primitive on the two operands. -/
theorem prim_eval (a b : BExp) (IHa : ExpOK sg L inp senv mem a)
    (IHb : ExpOK sg L inp senv mem b) (P : LcnfPrimOp) (res : UInt64)
    (hP : evalPrimOp P (UInt64.ofBitVec (a.eval senv)) (UInt64.ofBitVec (b.eval senv)) =
      some res) (r : Nat) (env : LcnfEnv) (hE : EnvOK L inp env mem) :
    ∃ env', Bound L inp mem env env' r res ∧ ∀ k f jps,
      evalLcnf ((f + 1) + (expFuel sg a + rhsFuel sg b)) env jps
          (trExp sg L a r (withRhs sg b r (trExp sg L b (r + 1)) fun y =>
            .letVal (tmpP r) (.primOp P (tmp r) y) k)) = evalLcnf f env' jps k := by
  obtain ⟨env2, y, hB2, hy, hrun⟩ := binary_eval hH a b IHa IHb r env hE
  refine ⟨env2.set (vTmp r) (.u64 res), ⟨hB2.1.setTmp r _, LcnfEnv.set_self _ _ _, ?_⟩, ?_⟩
  · intro x hx hxt
    rw [LcnfEnv.set_ne _ _ _ _ (by omega)]; exact hB2.2.2 x hx hxt
  · intro k f jps
    rw [hrun]
    exact step_prim f env2 jps _ _ _ _ _ _ _ _ (evalArgU64_var env2 hB2.2.1) hy hP

/-- **The code of an expression computes `BExp.eval`.** -/
theorem trExp_eval : ∀ (e : BExp), e.wf senv.length = true → ExpOK sg L inp senv mem e
  | .const w, _, r, env, hE => by
    refine ⟨env.set (vTmp r) (.u64 (UInt64.ofBitVec w)),
      ⟨hE.setTmp r _, LcnfEnv.set_self _ _ _, fun x hx _ => LcnfEnv.set_ne _ _ _ _ (by omega)⟩, ?_⟩
    intro k f jps
    exact step_letVal f env jps (vTmp r) _ _ k rfl
  | .var i, hw, r, env, hE => by
    simp only [BExp.wf, decide_eq_true_eq] at hw
    exact loadSlot_eval hfit hH hn i hw r env hE
  | .op o a b, hw, r, env, hE => by
    simp only [BExp.wf, Bool.and_eq_true] at hw
    obtain ⟨env', hB, hrun⟩ := prim_eval hH a b (trExp_eval a hw.1) (trExp_eval b hw.2)
      (binPrim o) (UInt64.ofBitVec (binopW o (a.eval senv) (b.eval senv))) (by cases o <;> exact congrArg some (UInt64.eq_of_toBitVec_eq (by simp [binopW]))) r env hE
    refine ⟨env', hB, fun k f jps => ?_⟩
    rw [show f + expFuel sg (.op o a b) = (f + 1) + (expFuel sg a + rhsFuel sg b) from by
      simp only [expFuel, rhsFuel, rhsFuel']; omega]
    exact hrun k f jps
  | .mul a b, hw, r, env, hE => by
    simp only [BExp.wf, Bool.and_eq_true] at hw
    obtain ⟨env', hB, hrun⟩ := prim_eval hH a b (trExp_eval a hw.1) (trExp_eval b hw.2)
      .mul64 _ rfl r env hE
    refine ⟨env', hB, fun k f jps => ?_⟩
    rw [show f + expFuel sg (.mul a b) = (f + 1) + (expFuel sg a + rhsFuel sg b) from by
      simp only [expFuel, rhsFuel, rhsFuel']; omega]
    exact hrun k f jps
  | .cmp c a b, hw, r, env, hE => by
    simp only [BExp.wf, Bool.and_eq_true] at hw
    have IHa := trExp_eval a hw.1
    have IHb := trExp_eval b hw.2
    have hc := cmp_bridge (a.eval senv) (b.eval senv)
    cases c
    case Equal =>
      obtain ⟨env', hB, hrun⟩ := prim_eval hH a b IHa IHb .cmpEq _ hc.1 r env hE
      refine ⟨env', hB, fun k f jps => ?_⟩
      rw [show f + expFuel sg (.cmp .Equal a b) = (f + 1) + (expFuel sg a + rhsFuel sg b) from by
        simp only [expFuel, rhsFuel, rhsFuel']; omega]
      exact hrun k f jps
    case NotEqual =>
      obtain ⟨env', hB, hrun⟩ := prim_eval hH a b IHa IHb .cmpNe _ hc.2.1 r env hE
      refine ⟨env', hB, fun k f jps => ?_⟩
      rw [show f + expFuel sg (.cmp .NotEqual a b) = (f + 1) + (expFuel sg a + rhsFuel sg b) from by
        simp only [expFuel, rhsFuel, rhsFuel']; omega]
      exact hrun k f jps
    case Lower =>
      obtain ⟨env', hB, hrun⟩ := prim_eval hH a b IHa IHb .cmpUlt _ hc.2.2.1 r env hE
      refine ⟨env', hB, fun k f jps => ?_⟩
      rw [show f + expFuel sg (.cmp .Lower a b) = (f + 1) + (expFuel sg a + rhsFuel sg b) from by
        simp only [expFuel, rhsFuel, rhsFuel']; omega]
      exact hrun k f jps
    case NotLower =>
      obtain ⟨env', hB, hrun⟩ := prim_eval hH a b IHa IHb .cmpUge _ hc.2.2.2.1 r env hE
      refine ⟨env', hB, fun k f jps => ?_⟩
      rw [show f + expFuel sg (.cmp .NotLower a b) = (f + 1) + (expFuel sg a + rhsFuel sg b) from by
        simp only [expFuel, rhsFuel, rhsFuel']; omega]
      exact hrun k f jps
    case Less =>
      obtain ⟨env', hB, hrun⟩ := prim_eval hH a b IHa IHb .cmpLt _ hc.2.2.2.2.1 r env hE
      refine ⟨env', hB, fun k f jps => ?_⟩
      rw [show f + expFuel sg (.cmp .Less a b) = (f + 1) + (expFuel sg a + rhsFuel sg b) from by
        simp only [expFuel, rhsFuel, rhsFuel']; omega]
      exact hrun k f jps
    case NotLess =>
      obtain ⟨env', hB, hrun⟩ := prim_eval hH a b IHa IHb .cmpGe _ hc.2.2.2.2.2 r env hE
      refine ⟨env', hB, fun k f jps => ?_⟩
      rw [show f + expFuel sg (.cmp .NotLess a b) = (f + 1) + (expFuel sg a + rhsFuel sg b) from by
        simp only [expFuel, rhsFuel, rhsFuel']; omega]
      exact hrun k f jps
    case Test =>
      obtain ⟨env2, y, hB2, hy, hrun⟩ := binary_eval hH a b IHa IHb r env hE
      have ha := evalArgU64_var env2 hB2.2.1
      refine ⟨(env2.set (vTmp r) (.u64 (UInt64.ofBitVec (a.eval senv) &&&
          UInt64.ofBitVec (b.eval senv)))).set (vTmp r)
          (.u64 (UInt64.ofBitVec (boolWord (wordCmp .Test (a.eval senv) (b.eval senv))))),
        ⟨(hB2.1.setTmp r _).setTmp r _, LcnfEnv.set_self _ _ _, ?_⟩, ?_⟩
      · intro x hx hxt
        rw [LcnfEnv.set_ne _ _ _ _ (by omega), LcnfEnv.set_ne _ _ _ _ (by omega)]
        exact hB2.2.2 x hx hxt
      · intro k f jps
        rw [show f + expFuel sg (.cmp .Test a b) = ((f + 1) + 1) + (expFuel sg a + rhsFuel sg b)
          from by simp only [expFuel, rhsFuel, rhsFuel']; omega]
        rw [trExp, hrun]
        refine (step_prim (f + 1) env2 jps (vTmp r) .and64 (tmp r) y _ _ _ _ ha hy rfl).trans
          (step_prim f _ jps (vTmp r) .cmpEq (tmp r) (.litU64 0) _ 0 _ k
            (evalArgU64_var _ (LcnfEnv.set_self _ _ _)) rfl ?_)
        simp only [evalPrimOp, boolWord_u64, wordCmp]
        have := eq_bridge (a.eval senv &&& b.eval senv) 0
        exact congrArg (fun x => some (if x then (1 : UInt64) else 0)) this
    case NotTest =>
      obtain ⟨env2, y, hB2, hy, hrun⟩ := binary_eval hH a b IHa IHb r env hE
      have ha := evalArgU64_var env2 hB2.2.1
      refine ⟨(env2.set (vTmp r) (.u64 (UInt64.ofBitVec (a.eval senv) &&&
          UInt64.ofBitVec (b.eval senv)))).set (vTmp r)
          (.u64 (UInt64.ofBitVec (boolWord (wordCmp .NotTest (a.eval senv) (b.eval senv))))),
        ⟨(hB2.1.setTmp r _).setTmp r _, LcnfEnv.set_self _ _ _, ?_⟩, ?_⟩
      · intro x hx hxt
        rw [LcnfEnv.set_ne _ _ _ _ (by omega), LcnfEnv.set_ne _ _ _ _ (by omega)]
        exact hB2.2.2 x hx hxt
      · intro k f jps
        rw [show f + expFuel sg (.cmp .NotTest a b) = ((f + 1) + 1) + (expFuel sg a + rhsFuel sg b)
          from by simp only [expFuel, rhsFuel, rhsFuel']; omega]
        rw [trExp, hrun]
        refine (step_prim (f + 1) env2 jps (vTmp r) .and64 (tmp r) y _ _ _ _ ha hy rfl).trans
          (step_prim f _ jps (vTmp r) .cmpNe (tmp r) (.litU64 0) _ 0 _ k
            (evalArgU64_var _ (LcnfEnv.set_self _ _ _)) rfl ?_)
        simp only [evalPrimOp, boolWord_u64, wordCmp]
        have := ne_bridge (a.eval senv &&& b.eval senv) 0
        exact congrArg (fun x => some (if x then (1 : UInt64) else 0)) this
  | .shift s a m, hw, r, env, hE => by
    simp only [BExp.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨env1, hB1, hrun⟩ := trExp_eval a hw.2 r env hE
    have ha := evalArgU64_var env1 hB1.2.1
    cases s
    case Ror =>
      refine ⟨((env1.set (vTmp (r + 1)) (.u64 (UInt64.ofBitVec (a.eval senv) >>>
          (UInt64.ofNat m &&& 63)))).set (vTmp r) (.u64 (UInt64.ofBitVec (a.eval senv) <<<
          (UInt64.ofNat ((64 - m) % 64) &&& 63)))).set (vTmp r)
          (.u64 (UInt64.ofBitVec (shiftW .Ror (a.eval senv) m))),
        ⟨((hB1.1.setTmp _ _).setTmp _ _).setTmp _ _, LcnfEnv.set_self _ _ _, ?_⟩, ?_⟩
      · intro x hx hxt
        rw [LcnfEnv.set_ne _ _ _ _ (by omega), LcnfEnv.set_ne _ _ _ _ (by omega),
          LcnfEnv.set_ne _ _ _ _ (by simp only [vTmp] at hx ⊢; omega)]
        exact hB1.2.2 x hx hxt
      · intro k f jps
        rw [show f + expFuel sg (.shift .Ror a m) = (f + 3) + expFuel sg a from by
          simp only [expFuel]; omega]
        rw [trExp, hrun]
        refine (step_prim (f + 2) env1 jps (vTmp (r + 1)) .shr64 (tmp r) _ _ _ _ _ ha rfl rfl).trans
          ((step_prim (f + 1) _ jps (vTmp r) .shl64 (tmp r) _ _ _ _ _
          (evalArgU64_var _ (by
            rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTmp]; omega)]
            exact hB1.2.1))
          rfl rfl).trans ?_)
        refine step_prim f _ jps _ _ _ _ _ _ _ _
          (evalArgU64_var _ (LcnfEnv.set_self _ _ _))
          (evalArgU64_var _ (by
            rw [LcnfEnv.set_ne _ _ _ _ (by simp only [vTmp]; omega)]
            exact LcnfEnv.set_self _ _ _)) ?_
        show some _ = some _
        rw [ror_bridge _ _ hw.1]; rfl
    case Lsl =>
      refine ⟨env1.set (vTmp r) (.u64 (UInt64.ofBitVec (shiftW .Lsl (a.eval senv) m))),
        ⟨hB1.1.setTmp r _, LcnfEnv.set_self _ _ _, ?_⟩, ?_⟩
      · intro x hx hxt
        rw [LcnfEnv.set_ne _ _ _ _ (by omega)]; exact hB1.2.2 x hx hxt
      · intro k f jps
        rw [show f + expFuel sg (.shift .Lsl a m) = (f + 1) + expFuel sg a from by
          simp only [expFuel]; omega]
        rw [trExp, hrun]
        refine step_prim f env1 jps _ _ _ _ _ _ _ _ ha rfl ?_
        show some _ = some _
        rw [shl_bridge _ _ hw.1]; rfl
    case Lsr =>
      refine ⟨env1.set (vTmp r) (.u64 (UInt64.ofBitVec (shiftW .Lsr (a.eval senv) m))),
        ⟨hB1.1.setTmp r _, LcnfEnv.set_self _ _ _, ?_⟩, ?_⟩
      · intro x hx hxt
        rw [LcnfEnv.set_ne _ _ _ _ (by omega)]; exact hB1.2.2 x hx hxt
      · intro k f jps
        rw [show f + expFuel sg (.shift .Lsr a m) = (f + 1) + expFuel sg a from by
          simp only [expFuel]; omega]
        rw [trExp, hrun]
        refine step_prim f env1 jps _ _ _ _ _ _ _ _ ha rfl ?_
        show some _ = some _
        rw [shr_bridge _ _ hw.1]; rfl
    case Asr =>
      refine ⟨env1.set (vTmp r) (.u64 (UInt64.ofBitVec (shiftW .Asr (a.eval senv) m))),
        ⟨hB1.1.setTmp r _, LcnfEnv.set_self _ _ _, ?_⟩, ?_⟩
      · intro x hx hxt
        rw [LcnfEnv.set_ne _ _ _ _ (by omega)]; exact hB1.2.2 x hx hxt
      · intro k f jps
        rw [show f + expFuel sg (.shift .Asr a m) = (f + 1) + expFuel sg a from by
          simp only [expFuel]; omega]
        rw [trExp, hrun]
        refine step_prim f env1 jps _ _ _ _ _ _ _ _ ha rfl ?_
        show some _ = some _
        rw [asr_bridge _ _ hw.1]; rfl

omit hfit hH hn in
/-- The branch of a value: `t` unless it is `0`. -/
theorem ne_zero_branch (x : BitVec 64) (t e : LcnfCode) :
    (if evalJcc64 .ne (UInt64.ofBitVec x) 0 then t else e) = (if x = 0 then e else t) := by
  have h := ne_bridge x 0
  have h0 : (0 : UInt64) = UInt64.ofBitVec 0 := rfl
  rw [h0, h]
  by_cases hx : x = 0 <;> simp [hx]

/-- **The code of a condition continues with the branch its value selects.** -/
theorem trCond_eval (c : BExp) (hc : c.wf senv.length = true) (env : LcnfEnv)
    (hE : EnvOK L inp env mem) :
    ∃ env', EnvOK L inp env' mem ∧ ∀ t e f jps,
      evalLcnf (f + condFuel sg c) env jps (trCond sg L c 0 t e) =
        evalLcnf f env' jps (if c.eval senv = 0 then e else t) := by
  cases c
  case cmp cm a b =>
    simp only [BExp.wf, Bool.and_eq_true] at hc
    obtain ⟨env2, y, hB2, hy, hrun⟩ := binary_eval hH a b (trExp_eval hfit hH hn a hc.1)
      (trExp_eval hfit hH hn b hc.2) 0 env hE
    have ha := evalArgU64_var env2 hB2.2.1
    refine ⟨env2, hB2.1, fun t e f jps => ?_⟩
    rw [show f + condFuel sg (.cmp cm a b) = (f + 1) + (expFuel sg a + rhsFuel sg b) from by
      simp only [condFuel]; omega]
    simp only [trCond]
    rw [hrun]
    have hj := jcc_bridge cm (a.eval senv) (b.eval senv)
    have hv : (BExp.cmp cm a b).eval senv = boolWord (wordCmp cm (a.eval senv) (b.eval senv)) :=
      rfl
    simp only [hv, boolWord_eq_zero]
    cases cm <;> simp only [jccOf, Bool.false_eq_true, ↓reduceIte] at hj ⊢ <;>
      refine (step_if f env2 jps _ _ _ _ _ _ _ ha hy).trans ?_ <;> rw [hj] <;>
      cases wordCmp _ (a.eval senv) (b.eval senv) <;> rfl
  all_goals
    obtain ⟨env1, hB1, hrun⟩ := trExp_eval hfit hH hn _ hc 0 env hE
    refine ⟨env1, hB1.1, fun t e f jps => ?_⟩
    simp only [condFuel, trCond]
    rw [show ∀ x, f + (x + 1) = (f + 1) + x from fun x => by omega, hrun]
    refine (step_if f env1 jps _ _ _ _ _ _ _ (evalArgU64_var env1 hB1.2.1) rfl).trans ?_
    rw [ne_zero_branch]

end Exp

end SolanaLift.Compile.Bushel
