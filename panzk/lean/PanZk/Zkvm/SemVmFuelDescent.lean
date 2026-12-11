import PanZk.Zkvm.SemVmRegionsEmit
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmFuelDescent` — every call port of a region descends strictly in fuel

`PanZk.Zkvm.ExecLookup.exec_lookup_sound` needs, of every enabled lane, that each call it reads
has `fuel_in < ` the lane's own `fuel_in`. The subcall port of `SemReg.call` names `prevFuel`
(the region's running fuel) as the callee's `fuel_in`; the region's rows bind it:

* the preamble: `exec_en = en ∧ ¬(fuel_in < cost)` and `fuel_after_self = fuel_in - cost`;
* each call: `call_en = ok_bit & cond`, `fuel_out ≤ prev_fuel` when `call_en = 1`
  (`subcall_fuel_descent_sound`), `next_fuel = call_en ? fuel_out : prev_fuel`, and
  `next_ok = cur_ok_mask & ~child_fail`;
* each trap: `next_ok = prev_ok & (trap_en ^ 1)`.

`FuelInv` is the invariant "the ok bit is `0` or `1`; if the ok bit or mask is set then `en = 1`
and the running fuel is below `fuel_in`; every recorded subcall port with `en = 1` has
`fuel_in < ` the lane's". `fuelInv_init` (needs `1 ≤ cost`), `good_call`, `good_trapIf` and
`good_of_frame` (every other op only adds rows) carry it through any region program, and
`compile_subcall_fuel_strict` reads it off the compiled circuit: for every satisfying word
assignment, **every subcall port with `en = 1` has `fuel_in < fuel_in` of its lane**. It is
instantiated for the regions of the books whose ports `sem_vm` links (`books_fuel_strict`).

`cost ≥ 1` carries weight: `tooth_cost_zero_no_descent` is a satisfying preamble with
`cost = 0`, `exec_en = 1` and `fuel_after_self = fuel_in`. Rust checks the book's `cost` field
(`SemVmProgram::new`, `from_lean_book_bytes`); for Lean-emitted books that field and the
circuit's constant come from the same `CompiledSemRegion`.
-/

namespace PanZk.Zkvm.SemVmFuelDescent

open PanZk.Zkvm.WordCompile PanZk.Zkvm.SemVmRegionsEmit

set_option autoImplicit false

/-! ## 1. Bit facts -/

theorem bv_one_getLsbD_succ (i : Nat) : (1#64 : BitVec 64).getLsbD (i + 1) = false := by
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : 1 / 2 ^ (i + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
  simp [hdiv]

theorem and_one_cases (x : BitVec 64) : x &&& 1#64 = 0#64 ∨ x &&& 1#64 = 1#64 := by
  cases h : x.getLsbD 0
  · left
    apply BitVec.eq_of_getLsbD_eq; intro i _
    rw [BitVec.getLsbD_and]
    cases i with
    | zero => rw [h]; rfl
    | succ i => rw [bv_one_getLsbD_succ]; simp
  · right
    apply BitVec.eq_of_getLsbD_eq; intro i _
    rw [BitVec.getLsbD_and]
    cases i with
    | zero => rw [h]; rfl
    | succ i => rw [bv_one_getLsbD_succ]; simp

theorem getLsbD0_and_one (x : BitVec 64) : (x &&& 1#64).getLsbD 0 = x.getLsbD 0 := by
  rw [BitVec.getLsbD_and]; simp

theorem bool_word_cases {x : BitVec 64} (h : x = 0#64 ∨ x = 1#64) :
    (x.getLsbD 0 = true → x = 1#64) := by
  rcases h with rfl | rfl <;> intro h0 <;> first | rfl | exact absurd h0 (by decide)

/-! ## 2. The invariant -/

/-- Every row of `rows` holds at `w`. -/
def RowsSat (rows : List WordAndRow) (w : Nat → BitVec 64) : Prop := ∀ r ∈ rows, r.Sat w

/-- The fuel invariant of a builder state. -/
def FuelInv (st : SemRegSt) : Prop :=
  ∀ w : Nat → BitVec 64, RowsSat st.revAndRows w →
    (w st.curOkBit = 0#64 ∨ w st.curOkBit = 1#64) ∧
    (((w st.curOkBit).getLsbD 0 = true ∨ (w st.curOkMask).getLsbD 0 = true) →
      w st.wEn = 1#64 ∧ (w st.curFuel).toNat < (w st.wFuelIn).toNat) ∧
    (∀ c ∈ st.revSubcalls, w c.enWord = 1#64 → (w c.fuelInWord).toNat < (w st.wFuelIn).toNat)

/-- An action preserves the invariant. -/
def Good {α : Type} (m : SemRegM α) : Prop := ∀ st, FuelInv st → FuelInv (m.run st).2

/-- An action only adds rows and keeps the fuel fields. -/
def Frame {α : Type} (m : SemRegM α) : Prop :=
  ∀ st, (m.run st).2.curFuel = st.curFuel ∧ (m.run st).2.curOkBit = st.curOkBit ∧
    (m.run st).2.curOkMask = st.curOkMask ∧ (m.run st).2.wEn = st.wEn ∧
    (m.run st).2.wFuelIn = st.wFuelIn ∧ (m.run st).2.revSubcalls = st.revSubcalls ∧
    ∀ r ∈ st.revAndRows, r ∈ (m.run st).2.revAndRows

theorem good_of_frame {α : Type} {m : SemRegM α} (h : Frame m) : Good m := by
  intro st hinv w hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h st
  have := hinv w (fun r hr => hw r (h7 r hr))
  rw [h1, h2, h3, h4, h5, h6]
  exact this

theorem frame_bind {α β : Type} {m : SemRegM α} {f : α → SemRegM β} (hm : Frame m)
    (hf : ∀ a, Frame (f a)) : Frame (m >>= f) := by
  intro st
  have e : (m >>= f).run st = (f (m.run st).1).run (m.run st).2 := rfl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hm st
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hf (m.run st).1 (m.run st).2
  rw [e]
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    fun r hr => b7 r (a7 r hr)⟩

theorem good_bind {α β : Type} {m : SemRegM α} {f : α → SemRegM β} (hm : Good m)
    (hf : ∀ a, Good (f a)) : Good (m >>= f) := by
  intro st hinv
  have e : (m >>= f).run st = (f (m.run st).1).run (m.run st).2 := rfl
  rw [e]
  exact hf _ _ (hm st hinv)

theorem frame_pure {α : Type} (a : α) : Frame (pure a : SemRegM α) :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem good_pure {α : Type} (a : α) : Good (pure a : SemRegM α) := good_of_frame (frame_pure a)

theorem frame_get : Frame (get : SemRegM SemRegSt) :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem frame_modify (f : SemRegSt → SemRegSt)
    (hf : ∀ s, (f s).curFuel = s.curFuel ∧ (f s).curOkBit = s.curOkBit ∧ (f s).curOkMask = s.curOkMask ∧
      (f s).wEn = s.wEn ∧ (f s).wFuelIn = s.wFuelIn ∧ (f s).revSubcalls = s.revSubcalls ∧
      ∀ r ∈ s.revAndRows, r ∈ (f s).revAndRows) :
    Frame (modify f : SemRegM Unit) := fun s => hf s

theorem frame_allocWord : Frame SemReg.allocWord :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem frame_allocOracle : Frame SemReg.allocOracle :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem frame_pushRow (r : WordAndRow) : Frame (SemReg.pushRow r) :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => List.mem_cons_of_mem _ h⟩

theorem frame_pushMul (r : IntMul64Row) : Frame (SemReg.pushMul r) :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem frame_pushBody (op : SemBodyOp) : Frame (SemReg.pushBody op) :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

/-- Unfold a composite op into binds of primitives and close it. -/
macro "frame_tac" : tactic => `(tactic| repeat' (first
  | exact frame_allocWord | exact frame_allocOracle | exact frame_pushRow _ | exact frame_pushMul _
  | exact frame_pushBody _ | exact frame_get | exact frame_pure _
  | (apply frame_modify; intro s; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩)
  | (apply frame_bind) | (intro _) | split))

theorem frame_arg0 : Frame SemReg.arg0 := by unfold SemReg.arg0; frame_tac
theorem frame_arg1 : Frame SemReg.arg1 := by unfold SemReg.arg1; frame_tac
theorem frame_constU64 (v : BitVec 64) : Frame (SemReg.constU64 v) := by unfold SemReg.constU64; frame_tac
theorem frame_xor (a b : Nat) : Frame (SemReg.xor a b) := by unfold SemReg.xor; frame_tac
theorem frame_and (a b : Nat) : Frame (SemReg.and a b) := by unfold SemReg.and; frame_tac
theorem frame_or (a b : Nat) : Frame (SemReg.or a b) := by unfold SemReg.or; frame_tac
theorem frame_not (a : Nat) : Frame (SemReg.not a) := by unfold SemReg.not; frame_tac
theorem frame_shift (a : Nat) (op : ShiftOp) : Frame (SemReg.shift a op) := by
  unfold SemReg.shift; frame_tac
theorem frame_shl (a : Nat) (s : UInt8) : Frame (SemReg.shl a s) := frame_shift _ _
theorem frame_shr (a : Nat) (s : UInt8) : Frame (SemReg.shr a s) := frame_shift _ _
theorem frame_rotr64 (a : Nat) (s : UInt8) : Frame (SemReg.rotr64 a s) := frame_shift _ _
theorem frame_add64 (a b : Nat) : Frame (SemReg.add64 a b) := by unfold SemReg.add64; frame_tac
theorem frame_add64Const (a : Nat) (k : BitVec 64) : Frame (SemReg.add64Const a k) := by
  unfold SemReg.add64Const; frame_tac
theorem frame_sub64Const (a : Nat) (k : BitVec 64) : Frame (SemReg.sub64Const a k) := by
  unfold SemReg.sub64Const; frame_tac
theorem frame_eqBit (a b : Nat) : Frame (SemReg.eqBit a b) := by unfold SemReg.eqBit; frame_tac
theorem frame_isZeroBit (a : Nat) : Frame (SemReg.isZeroBit a) := by unfold SemReg.isZeroBit; frame_tac
theorem frame_neZeroBit (a : Nat) : Frame (SemReg.neZeroBit a) := by
  unfold SemReg.neZeroBit; exact frame_bind (frame_isZeroBit _) (fun _ =>
    frame_bind (frame_constU64 _) (fun _ => frame_xor _ _))
theorem frame_bit0ToMask (b : Nat) : Frame (SemReg.bit0ToMask b) := by
  unfold SemReg.bit0ToMask; exact frame_bind (frame_constU64 _) (fun _ =>
    frame_bind (frame_and _ _) (fun _ => by frame_tac))
theorem frame_mux (m t f : Nat) : Frame (SemReg.mux m t f) := by unfold SemReg.mux; frame_tac
theorem frame_mul64 (a b : Nat) : Frame (SemReg.mul64 a b) := by unfold SemReg.mul64; frame_tac
theorem frame_emitOpEnable (c : Nat) : Frame (SemReg.emitOpEnable c) := by
  unfold SemReg.emitOpEnable; frame_tac
theorem frame_consAlloc (c a b : Nat) : Frame (SemReg.consAlloc c a b) := by
  unfold SemReg.consAlloc
  refine frame_bind frame_get (fun _ => frame_bind (frame_emitOpEnable _) (fun _ => ?_))
  frame_tac
theorem frame_consRead (c p : Nat) : Frame (SemReg.consRead c p) := by
  unfold SemReg.consRead
  refine frame_bind frame_get (fun _ => frame_bind (frame_emitOpEnable _) (fun _ => ?_))
  frame_tac
theorem frame_hashAlloc (c v0 v1 v2 v3 : Nat) : Frame (SemReg.hashAlloc c v0 v1 v2 v3) := by
  unfold SemReg.hashAlloc
  refine frame_bind frame_get (fun _ => frame_bind (frame_emitOpEnable _) (fun _ => ?_))
  frame_tac
theorem frame_hashRead (c p : Nat) : Frame (SemReg.hashRead c p) := by
  unfold SemReg.hashRead
  refine frame_bind frame_get (fun _ => frame_bind (frame_emitOpEnable _) (fun _ => ?_))
  frame_tac
theorem frame_arenaReadWord (c a : Nat) : Frame (SemReg.arenaReadWord c a) := by
  unfold SemReg.arenaReadWord; frame_tac
theorem frame_hash64 (c : Nat) (ins : List Nat) : Frame (SemReg.hash64 c ins) := by
  unfold SemReg.hash64; frame_tac

/-! ## 3. The three state changers -/

theorem rowsSat_cons {r : WordAndRow} {rows : List WordAndRow} {w : Nat → BitVec 64}
    (h : RowsSat (r :: rows) w) : r.Sat w ∧ RowsSat rows w :=
  ⟨h r List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- **The preamble starts the invariant** (`1 ≤ cost`). -/
theorem fuelInv_init (regionId : Nat) (name : String) (cost : Nat) (h1 : 1 ≤ cost)
    (h64 : cost < 2 ^ 64) : FuelInv (SemReg.initState regionId name cost) := by
  intro w hw
  have hpre := SemReg.preamble_rows_sound regionId cost h64 w (fun r hr => hw r (by
    simpa [SemReg.initState] using hr))
  obtain ⟨hEn, _, hOof, hExecEn, _⟩ := hpre
  have hrows : ∀ r ∈ [
      add64Row WordLin.zero (WordLin.word 0).notC 6 true,
      add64Row (WordLin.word 4) (WordLin.const (BitVec.ofNat 64 cost)).notC 7 true,
      (⟨WordLin.word 6, (WordLin.word 8).notC, WordLin.word 9⟩ : WordAndRow)], r.Sat w := by
    intro r hr
    apply hw r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [SemReg.initState, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false]
    rcases hr with rfl | rfl | rfl <;> simp
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hrows
  obtain ⟨r6, r7, r9⟩ := hrows
  have h6 := sub64Row_sound WordLin.allId_zero (WordLin.allId_word 0) 6 w r6
  simp only [WordLin.eval_zero, WordLin.eval_word] at h6
  have h7 := sub64Row_sound (WordLin.allId_word 4) (WordLin.allId_const (BitVec.ofNat 64 cost)) 7 w r7
  simp only [WordLin.eval_word, WordLin.eval_const] at h7
  have h9 := (WordAndRow.sat_iff _ w).mp r9
  simp only [WordLin.eval_word, WordLin.eval_notC] at h9
  refine ⟨?_, fun hbit => ?_, fun c hc => ?_⟩
  · change w 10 = 0#64 ∨ w 10 = 1#64
    rw [hExecEn]; split <;> simp
  rotate_left
  · change c ∈ ([] : List SubcallPortMeta) at hc
    simp at hc
  change (w 10).getLsbD 0 = true ∨ (w 9).getLsbD 0 = true at hbit
  change w 0 = 1#64 ∧ (w 7).toNat < (w 4).toNat
  · have hcost : (BitVec.ofNat 64 cost).toNat = cost := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h64
    -- both bits force `en = 1` and `¬ fuel_in < cost`
    have hgood : w 0 = 1#64 ∧ ¬ (w 4).toNat < cost := by
      rcases hbit with hb | hb
      · rw [hExecEn] at hb
        by_cases hc : w 0 = 1#64 ∧ ¬ (w 4).toNat < cost
        · exact hc
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hb; exact absurd hb (by decide)
      · rw [← h9, h6, hOof] at hb
        rcases hEn with h0 | h0 <;> rw [h0] at hb
        · by_cases hlt : (w 4).toNat < cost <;> simp [hlt] at hb
        · by_cases hlt : (w 4).toNat < cost <;> simp [hlt] at hb
          exact ⟨h0, hlt⟩
    refine ⟨hgood.1, ?_⟩
    rw [h7, BitVec.toNat_sub, hcost]
    have := (w 4).isLt
    have := hgood.2
    omega

/-- **A call keeps the invariant.** -/
theorem good_call (c k a0 a1 : Nat) : Good (SemReg.call c k a0 a1) := by
  intro st hinv w hw
  let n := st.nextWord
  have hR : ((SemReg.call c k a0 a1).run st).2.revAndRows =
      ⟨WordLin.word (n + 13), WordLin.const 1#64, WordLin.word (n + 14)⟩ ::
      ⟨WordLin.word st.curOkMask, (WordLin.word (n + 11)).notC, WordLin.word (n + 13)⟩ ::
      muxRow (WordLin.word (n + 11)) (WordLin.word (n + 5)) (WordLin.word st.curStatus) (n + 12) ::
      ⟨WordLin.word (n + 1), (WordLin.word (n + 10)).notC, WordLin.word (n + 11)⟩ ::
      sub64BorrowRow (WordLin.word (n + 5)) (WordLin.const 1#64) (n + 9) (n + 10) true ::
      add64Row (WordLin.word (n + 5)) (WordLin.const 1#64).notC (n + 9) true ::
      muxRow (WordLin.word (n + 1)) (WordLin.word (n + 4)) (WordLin.word st.curFuel) (n + 8) ::
      ⟨WordLin.word (n + 7), WordLin.word n, WordLin.zero⟩ ::
      sub64BorrowRow (WordLin.word st.curFuel) (WordLin.word (n + 4)) (n + 6) (n + 7) false ::
      add64Row (WordLin.word st.curFuel) (WordLin.word (n + 4)).notC (n + 6) true ::
      add64Row WordLin.zero (WordLin.word n).notC (n + 1) true ::
      ⟨WordLin.word st.curOkBit, WordLin.word c, WordLin.word n⟩ :: st.revAndRows := rfl
  have hF : ((SemReg.call c k a0 a1).run st).2.curFuel = n + 8 := rfl
  have hOk : ((SemReg.call c k a0 a1).run st).2.curOkBit = n + 14 := rfl
  have hOkM : ((SemReg.call c k a0 a1).run st).2.curOkMask = n + 13 := rfl
  have hEn : ((SemReg.call c k a0 a1).run st).2.wEn = st.wEn := rfl
  have hFi : ((SemReg.call c k a0 a1).run st).2.wFuelIn = st.wFuelIn := rfl
  have hSub : ((SemReg.call c k a0 a1).run st).2.revSubcalls =
      ⟨n, k, n + 2, a0, a1, st.curFuel, n + 3, n + 4, n + 5⟩ :: st.revSubcalls := rfl
  rw [hR] at hw
  obtain ⟨r14, hw⟩ := rowsSat_cons hw
  obtain ⟨r13, hw⟩ := rowsSat_cons hw
  obtain ⟨_, hw⟩ := rowsSat_cons hw
  obtain ⟨r11, hw⟩ := rowsSat_cons hw
  obtain ⟨_, hw⟩ := rowsSat_cons hw
  obtain ⟨_, hw⟩ := rowsSat_cons hw
  obtain ⟨r8, hw⟩ := rowsSat_cons hw
  obtain ⟨rG, hw⟩ := rowsSat_cons hw
  obtain ⟨rB, hw⟩ := rowsSat_cons hw
  obtain ⟨rD, hw⟩ := rowsSat_cons hw
  obtain ⟨r1, hw⟩ := rowsSat_cons hw
  obtain ⟨r0, hw⟩ := rowsSat_cons hw
  obtain ⟨hbool, hfuel, hsubs⟩ := hinv w hw
  rw [hF, hOk, hOkM, hEn, hFi, hSub]
  -- the row equations
  have e14 := (WordAndRow.sat_iff _ w).mp r14
  simp only [WordLin.eval_word, WordLin.eval_const] at e14
  have e13 := (WordAndRow.sat_iff _ w).mp r13
  simp only [WordLin.eval_word, WordLin.eval_notC] at e13
  have e0 := (WordAndRow.sat_iff _ w).mp r0
  simp only [WordLin.eval_word] at e0
  have e1 := sub64Row_sound WordLin.allId_zero (WordLin.allId_word n) (n + 1) w r1
  simp only [WordLin.eval_zero, WordLin.eval_word] at e1
  have e8 := (muxRow_sat_iff _ _ _ _ w).mp r8
  simp only [WordLin.eval_word] at e8
  -- `call_en ∈ {0, 1}`, and `= 1` only if the ok bit is `1`
  have hcallEn : (w n = 0#64 ∨ w n = 1#64) ∧ (w n = 1#64 → w st.curOkBit = 1#64) := by
    rw [← e0]
    rcases hbool with h | h <;> rw [h]
    · simp
    · refine ⟨?_, fun _ => rfl⟩
      rw [BitVec.and_comm]; exact and_one_cases _
  have hstep : (w st.curOkMask).getLsbD 0 = true →
      w st.wEn = 1#64 ∧ (w (n + 8)).toNat < (w st.wFuelIn).toNat := by
    intro hm
    obtain ⟨hen1, hlt⟩ := hfuel (Or.inr hm)
    refine ⟨hen1, ?_⟩
    rcases hcallEn.1 with h | h
    · rw [e8, e1, h]; simp; exact hlt
    · have hle := SemReg.subcall_fuel_descent_sound st.curFuel (n + 4) (n + 6) (n + 7) n w rD rB rG h
      rw [e8, e1, h]
      have : (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 := by decide
      rw [this, BitVec.allOnes_and, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      omega
  refine ⟨?_, fun hb => ?_, fun cm hcm hen => ?_⟩
  · rw [← e14]; exact and_one_cases _
  · apply hstep
    have hm13 : (w (n + 13)).getLsbD 0 = true := by
      rcases hb with hb | hb
      · rw [← e14, getLsbD0_and_one] at hb; exact hb
      · exact hb
    rw [← e13, BitVec.getLsbD_and] at hm13
    simp only [Bool.and_eq_true] at hm13
    exact hm13.1
  · rcases List.mem_cons.mp hcm with rfl | hcm'
    · have hok := hcallEn.2 hen
      exact (hfuel (Or.inl (by rw [hok]; rfl))).2
    · exact hsubs cm hcm' hen

/-- **A trap keeps the invariant.** -/
theorem good_trapIf (c : Nat) : Good (SemReg.trapIf c) := by
  intro st hinv w hw
  let n := st.nextWord
  have hR : ((SemReg.trapIf c).run st).2.revAndRows =
      add64Row WordLin.zero (WordLin.word (n + 3)).notC (n + 4) true ::
      ⟨WordLin.word st.curOkBit, (WordLin.word n).xorC (WordLin.const 1#64), WordLin.word (n + 3)⟩ ::
      muxRow (WordLin.word (n + 1)) (WordLin.const 2#64) (WordLin.word st.curStatus) (n + 2) ::
      add64Row WordLin.zero (WordLin.word n).notC (n + 1) true ::
      ⟨WordLin.word st.curOkBit, WordLin.word c, WordLin.word n⟩ :: st.revAndRows := rfl
  have hF : ((SemReg.trapIf c).run st).2.curFuel = st.curFuel := rfl
  have hOk : ((SemReg.trapIf c).run st).2.curOkBit = n + 3 := rfl
  have hOkM : ((SemReg.trapIf c).run st).2.curOkMask = n + 4 := rfl
  have hEn : ((SemReg.trapIf c).run st).2.wEn = st.wEn := rfl
  have hFi : ((SemReg.trapIf c).run st).2.wFuelIn = st.wFuelIn := rfl
  have hSub : ((SemReg.trapIf c).run st).2.revSubcalls = st.revSubcalls := rfl
  rw [hR] at hw
  obtain ⟨r4, hw⟩ := rowsSat_cons hw
  obtain ⟨r3, hw⟩ := rowsSat_cons hw
  obtain ⟨_, hw⟩ := rowsSat_cons hw
  obtain ⟨_, hw⟩ := rowsSat_cons hw
  obtain ⟨_, hw⟩ := rowsSat_cons hw
  obtain ⟨hbool, hfuel, hsubs⟩ := hinv w hw
  rw [hF, hOk, hOkM, hEn, hFi, hSub]
  have e3 := (WordAndRow.sat_iff _ w).mp r3
  simp only [WordLin.eval_word, WordLin.eval_xorC, WordLin.eval_const] at e3
  have e4 := sub64Row_sound WordLin.allId_zero (WordLin.allId_word (n + 3)) (n + 4) w r4
  simp only [WordLin.eval_zero, WordLin.eval_word] at e4
  have hb3 : w (n + 3) = 0#64 ∨ w (n + 3) = 1#64 := by
    rw [← e3]
    rcases hbool with h | h <;> rw [h]
    · simp
    · rw [BitVec.and_comm]; exact and_one_cases _
  have hprev : (w (n + 3)).getLsbD 0 = true → (w st.curOkBit).getLsbD 0 = true := by
    intro h
    rw [← e3, BitVec.getLsbD_and] at h
    simp only [Bool.and_eq_true] at h
    exact h.1
  refine ⟨hb3, fun hb => hfuel (Or.inl (hprev ?_)), hsubs⟩
  rcases hb with hb | hb
  · exact hb
  · rw [e4] at hb
    rcases hb3 with h | h <;> rw [h] at hb ⊢ <;> first | rfl | exact absurd hb (by decide)

/-! ## 4. The compiled region -/

/-- **Strict fuel descent of every call port.** For a region program that keeps the invariant,
`1 ≤ cost < 2^64`, and any assignment satisfying the compiled circuit: every subcall port whose
`en` word is `1` names a callee `fuel_in` strictly below the lane's `fuel_in`. -/
theorem compile_subcall_fuel_strict (regionId : Nat) (name : String) (cost : Nat) (prog : SemRegM Nat)
    (hprog : Good prog) (h1 : 1 ≤ cost) (h64 : cost < 2 ^ 64) (w : Nat → BitVec 64)
    (hsat : (SemReg.compile regionId name cost prog).circuit.Sat w) :
    ∀ c ∈ (SemReg.compile regionId name cost prog).subcalls, w c.enWord = 1#64 →
      (w c.fuelInWord).toNat < (w (SemReg.compile regionId name cost prog).fuelInWord).toNat := by
  intro c hc hen
  have hinv := hprog _ (fuelInv_init regionId name cost h1 h64)
  have hrows : RowsSat (prog.run (SemReg.initState regionId name cost)).2.revAndRows w :=
    fun r hr => hsat.1 r (List.mem_append_left _ (List.mem_reverse.mpr hr))
  have hc' : c ∈ (prog.run (SemReg.initState regionId name cost)).2.revSubcalls :=
    List.mem_reverse.mp hc
  exact (hinv w hrows).2.2 c hc' hen

instance satDec (r : WordAndRow) (w : Nat → BitVec 64) : Decidable (r.Sat w) :=
  inferInstanceAs (Decidable ((r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w = 0#64))

/-- A preamble assignment with `cost = 0`. -/
def costZeroW : Nat → BitVec 64 := fun i =>
  if i = 0 then 1#64 else if i = 4 then 5#64 else if i = 6 then BitVec.allOnes 64
  else if i = 7 then 5#64 else if i = 9 then BitVec.allOnes 64 else if i = 10 then 1#64 else 0#64

/-- `cost = 0` leaves no descent: the preamble holds with `en = 1`, `exec_en = 1` and
`fuel_after_self = fuel_in = 5`, so a first call could pass the caller's own fuel. -/
theorem tooth_cost_zero_no_descent :
    (∀ r ∈ (SemReg.initState 0 "" 0).revAndRows, r.Sat costZeroW) ∧ costZeroW 10 = 1#64 ∧
      costZeroW 7 = costZeroW 4 := by
  decide

theorem good_forIn {α β : Type} (f : α → β → SemRegM (ForInStep β)) (hf : ∀ a b, Good (f a b)) :
    ∀ (l : List α) (b : β), Good (forIn l b f)
  | [], b => good_pure b
  | a :: l, b => by
    rw [List.forIn_cons]
    refine good_bind (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact good_pure b'
    | yield b' => exact good_forIn f hf l b'

/-- Good region programs: the binds of the ops above, with `call` and `trapIf`. -/
macro "good_tac" : tactic => `(tactic| repeat' (first
  | with_reducible exact good_call _ _ _ _ | with_reducible exact good_trapIf _ | with_reducible exact good_pure _
  | with_reducible exact good_of_frame (frame_arg0) | with_reducible exact good_of_frame (frame_arg1)
  | with_reducible exact good_of_frame (frame_constU64 _) | with_reducible exact good_of_frame (frame_xor _ _)
  | with_reducible exact good_of_frame (frame_and _ _) | with_reducible exact good_of_frame (frame_or _ _)
  | with_reducible exact good_of_frame (frame_not _) | with_reducible exact good_of_frame (frame_shl _ _)
  | with_reducible exact good_of_frame (frame_shr _ _) | with_reducible exact good_of_frame (frame_rotr64 _ _)
  | with_reducible exact good_of_frame (frame_add64 _ _) | with_reducible exact good_of_frame (frame_add64Const _ _)
  | with_reducible exact good_of_frame (frame_sub64Const _ _) | with_reducible exact good_of_frame (frame_eqBit _ _)
  | with_reducible exact good_of_frame (frame_isZeroBit _) | with_reducible exact good_of_frame (frame_neZeroBit _)
  | with_reducible exact good_of_frame (frame_bit0ToMask _) | with_reducible exact good_of_frame (frame_mux _ _ _)
  | with_reducible exact good_of_frame (frame_mul64 _ _) | with_reducible exact good_of_frame (frame_consAlloc _ _ _)
  | with_reducible exact good_of_frame (frame_consRead _ _) | with_reducible exact good_of_frame (frame_hashAlloc _ _ _ _ _)
  | with_reducible exact good_of_frame (frame_hashRead _ _) | with_reducible exact good_of_frame (frame_arenaReadWord _ _)
  | with_reducible exact good_of_frame (frame_hash64 _ _)
  | (with_reducible apply good_forIn; intro _ _) | (with_reducible apply good_bind) | (intro _) | split))

/-- The property `books_fuel_strict` states of a region. -/
def FuelStrict (r : CompiledSemRegion) : Prop :=
  ∀ w : Nat → BitVec 64, r.circuit.Sat w →
    ∀ c ∈ r.subcalls, w c.enWord = 1#64 → (w c.fuelInWord).toNat < (w r.fuelInWord).toNat

theorem fuelStrict_compile (regionId : Nat) (name : String) (cost : Nat) (prog : SemRegM Nat)
    (hprog : Good prog) (h1 : 1 ≤ cost) (h64 : cost < 2 ^ 64) :
    FuelStrict (SemReg.compile regionId name cost prog) :=
  fun w hsat => compile_subcall_fuel_strict regionId name cost prog hprog h1 h64 w hsat

theorem fuelStrict_recursiveTreeBook : ∀ r ∈ recursiveTreeBook.regions, FuelStrict r := by
  unfold recursiveTreeBook
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> apply fuelStrict_compile <;> first | decide | good_tac

theorem fuelStrict_lazyMerkleLoopBook : ∀ r ∈ lazyMerkleLoopBook.regions, FuelStrict r := by
  unfold lazyMerkleLoopBook
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  apply fuelStrict_compile <;> first | decide | good_tac

theorem fuelStrict_dynamicDispatchBook : ∀ r ∈ dynamicDispatchBook.regions, FuelStrict r := by
  unfold dynamicDispatchBook
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply fuelStrict_compile <;> first | decide | good_tac

theorem fuelStrict_guardedTrapBook : ∀ r ∈ guardedTrapBook.regions, FuelStrict r := by
  unfold guardedTrapBook
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  apply fuelStrict_compile <;> first | decide | good_tac

theorem fuelStrict_skewedMultiRegionBook : ∀ r ∈ skewedMultiRegionBook.regions, FuelStrict r := by
  unfold skewedMultiRegionBook
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply fuelStrict_compile <;> first | decide | good_tac

theorem fuelStrict_obliviousBranchLoopBook : ∀ r ∈ obliviousBranchLoopBook.regions, FuelStrict r := by
  unfold obliviousBranchLoopBook
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply fuelStrict_compile <;> first | decide | good_tac

theorem fuelStrict_secretTripCountBook : ∀ r ∈ secretTripCountBook.regions, FuelStrict r := by
  unfold secretTripCountBook
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_⟩ <;> apply fuelStrict_compile <;> first | decide | good_tac

/-- **Every call port of every book region descends strictly in fuel**: the seven Lean books
whose `WPRG`/`SVB1` artifacts `sem_vm` loads. -/
theorem books_fuel_strict : ∀ b ∈ [recursiveTreeBook, lazyMerkleLoopBook, dynamicDispatchBook,
    guardedTrapBook, skewedMultiRegionBook, obliviousBranchLoopBook, secretTripCountBook],
    ∀ r ∈ b.regions, FuelStrict r := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨fuelStrict_recursiveTreeBook, fuelStrict_lazyMerkleLoopBook, fuelStrict_dynamicDispatchBook,
    fuelStrict_guardedTrapBook, fuelStrict_skewedMultiRegionBook, fuelStrict_obliviousBranchLoopBook,
    fuelStrict_secretTripCountBook⟩

#assert_std_axioms good_call
#assert_std_axioms good_trapIf
#assert_std_axioms fuelInv_init
#assert_std_axioms compile_subcall_fuel_strict
#assert_std_axioms books_fuel_strict
#assert_std_axioms tooth_cost_zero_no_descent

end PanZk.Zkvm.SemVmFuelDescent
