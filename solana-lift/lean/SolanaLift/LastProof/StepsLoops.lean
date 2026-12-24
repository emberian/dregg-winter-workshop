-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Steps
import SolanaLift.LastProof.Wired

/-!
# `SolanaLift.LastProof.StepsLoops` — the contracts of the steps whose functions loop

`stepOk_dot`: `dotExtF` leaves at `d` the sum of the `count` products of the elements at `a + 24 j` and `b + 24 j`.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

/-! ## Words, conditions and loops -/

theorem sext_ofNat {n : Nat} (h : n < 2 ^ 31) : sext32To64 (Int32.ofNat n) = UInt64.ofNat n := by
  unfold sext32To64
  rw [Int32.toInt_ofNat_of_lt h, Int64.ofInt_eq_ofNat, Int64.toUInt64_ofNat']

theorem holds_ne0r (r : Reg) (u : St) : Cond.holds ⟨.ne, r, .imm 0⟩ u = (u.reg r != 0) := by
  simp [Cond.holds, Src.val, evalJcc64, show sext32To64 0 = 0 by decide]

theorem toNat_dec {w : UInt64} (h : 1 ≤ w.toNat) : (w + 0xffffffffffffffff).toNat = w.toNat - 1 := by
  rw [UInt64.toNat_add]
  simp only [UInt64.reduceToNat]
  have := w.toNat_lt
  omega

theorem adr_add (x y : Nat) : adr (x + y) = adr x + adr y := UInt64.ofNat_add x y

theorem adr_step (x k : Nat) : adr (x + 24 * k) + 24 = adr (x + 24 * (k + 1)) := by
  rw [show x + 24 * (k + 1) = x + 24 * k + 24 by omega, adr_add (x + 24 * k) 24]
  rfl

/-- A loop that goes on, read by an invariant: each round from a state where `I` holds ends where `Q` holds if the loop ends there, and
where `I` holds again if it goes round. -/
theorem loop_inv {fs : List Code} {D : Nat} {b : Code} {c : Cond} (I Q : St → Prop)
    (step : ∀ u m v, I u → Exec fs D b u m v → (c.holds v = false → Q v) ∧ (c.holds v = true → I v)) :
    ∀ n u v, Exec fs D (.loop b c) u n v → I u → Q v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v h hu
    cases h with
    | done hb hc => exact (step _ _ _ hu hb).1 hc
    | again hb hc hl => exact ih _ (by omega) _ _ hl ((step _ _ _ hu hb).2 hc)

/-! ## Bytes -/

theorem sub_lt_iff (w c n : UInt64) (hc : c.toNat + n.toNat ≤ 2 ^ 64) :
    (w - c < n) ↔ (c.toNat ≤ w.toNat ∧ w.toNat < c.toNat + n.toNat) := by
  rw [UInt64.lt_iff_toNat_lt, sub_toNat]
  have := w.toNat_lt
  split <;> omega

theorem zero_shr (y : UInt64) : ((0 : UInt64) >>> y).toUInt8 = 0 := by
  have : (0 : UInt64) >>> y = 0 := UInt64.toNat_inj.mp (by simp)
  rw [this]
  rfl

/-- The bytes after three words are stored at `A`, `A + 8` and `A + 16`, the last two zero. -/
theorem put3_byte (b : Bytes) (A v z : UInt64) :
    put64 (put64 (put64 b A v) (A + 8) 0) (A + 16) 0 z =
      if (z - A).toNat < 8 then (v >>> (8 * (z - A))).toUInt8 else if (z - A).toNat < 24 then 0 else b z := by
  have e8 : z - (A + 8) = z - A - 8 := by grind
  have e16 : z - (A + 16) = z - A - 16 := by grind
  have l8 := sub_lt_iff (z - A) 8 8 (by decide)
  have l16 := sub_lt_iff (z - A) 16 8 (by decide)
  have l0 : z - A < 8 ↔ (z - A).toNat < 8 := UInt64.lt_iff_toNat_lt
  simp only [UInt64.reduceToNat, Nat.reduceAdd] at l8 l16 l0
  simp only [put64, e8, e16, l8, l16, l0, zero_shr]
  repeat' split
  all_goals first | rfl | (exfalso; omega)

theorem one_byte (w : UInt64) (h : w.toNat < 8) : ((1 : UInt64) >>> (8 * w)).toUInt8 = if w.toNat = 0 then 1 else 0 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ w = UInt64.ofNat k := ⟨w.toNat, h, (UInt64.ofNat_toNat ..).symm⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Word `i` of bytes that are `x` at `A` and zero up to `A + 24`. -/
theorem get32_ref (A : UInt64) (x : UInt8) (hx : x = 0 ∨ x = 1) (i : Nat) (hi : i < 6) :
    (get32 (fun z => if (z - A).toNat = 0 then x else 0) (A + cOf i)).toNat = if i = 0 then x.toNat else 0 := by
  have e : ∀ c : UInt64, A + cOf i + c - A = cOf i + c := fun c => by grind
  have e0 : A + cOf i - A = cOf i := by grind
  simp only [get32, e, e0]
  rcases hx with rfl | rfl <;>
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- What three stores of `v` (zero or one), `0`, `0` at `A` leave: the element `v`, canonical, and the bytes outside the 24 as they were. -/
theorem put3_elt (b : Bytes) (A v : UInt64) (hv : v = 0 ∨ v = 1) :
    (∀ z, ¬ (z - A < 24) → put64 (put64 (put64 b A v) (A + 8) 0) (A + 16) 0 z = b z) ∧
    Canon (put64 (put64 (put64 b A v) (A + 8) 0) (A + 16) 0) A ∧
    eltAt (put64 (put64 (put64 b A v) (A + 8) 0) (A + 16) 0) A = ofWords (fun i => if i = 0 then v.toNat else 0) := by
  have inside : ∀ z, (z - A).toNat < 24 → put64 (put64 (put64 b A v) (A + 8) 0) (A + 16) 0 z =
      if (z - A).toNat = 0 then v.toUInt8 else 0 := by
    intro z hz
    rw [put3_byte]
    by_cases h8 : (z - A).toNat < 8
    · rw [ite_eq_left h8]
      rcases hv with rfl | rfl
      · rw [zero_shr]; split <;> rfl
      · rw [one_byte _ h8]; rfl
    · rw [ite_eq_right h8, ite_eq_left hz, ite_eq_right (by omega)]
  have word : ∀ i, i < 6 → wd (put64 (put64 (put64 b A v) (A + 8) 0) (A + 16) 0) A i = if i = 0 then v.toNat else 0 := by
    intro i hi
    unfold wd
    rw [get32_congr (b' := fun z => if (z - A).toNat = 0 then v.toUInt8 else 0) (fun j hj => by
      apply inside
      have e : A + cOf i + j - A = cOf i + j := by grind
      rw [e, UInt64.toNat_add]
      have := cOf_le i
      have := UInt64.lt_iff_toNat_lt.mp hj
      simp only [UInt64.reduceToNat] at this
      omega)]
    rw [get32_ref A v.toUInt8 (by rcases hv with rfl | rfl <;> decide) i hi]
    rcases hv with rfl | rfl <;> rfl
  refine ⟨fun z hz => ?_, fun i hi => ?_, ?_⟩
  · rw [put3_byte, ite_eq_right, ite_eq_right]
    · rw [UInt64.lt_iff_toNat_lt] at hz; simp only [UInt64.reduceToNat] at hz; omega
    · rw [UInt64.lt_iff_toNat_lt] at hz; simp only [UInt64.reduceToNat] at hz; omega
  · rw [word i hi]
    rcases hv with rfl | rfl <;> split <;> decide
  · unfold eltAt
    exact ofWords_congr fun i hi => by rw [word i hi]

theorem ofWords_v0 : ofWords (fun i => if i = 0 then (0 : UInt64).toNat else 0) = CommRingOps.zero := by
  rw [← ofWords_zero]
  exact ofWords_congr fun i _ => by split <;> rfl

theorem ofWords_v1 : ofWords (fun i => if i = 0 then (1 : UInt64).toNat else 0) = CommRingOps.one := by
  rw [← ofWords_one]
  rfl

/-- An element apart from `D`, where the bytes outside `D`'s 24 are kept. -/
theorem elt_kept {b b' : Bytes} {A D : UInt64} (hk : ∀ z, ¬ (z - D < 24) → b' z = b z) (hs : Sep A D) :
    eltAt b' A = eltAt b A ∧ (Canon b A → Canon b' A) :=
  ⟨(eltAt_congr (kept_apart hk hs)).symm, canon_congr (kept_apart hk hs)⟩

theorem sepN_symm {a b : Nat} (h : SepN a b) : SepN b a := Or.symm h

/-! ## `dot` -/

theorem dotExtF_eq : dotExtF fMulAdd = .seq (.ops [mov r6 r2, mov r7 r3, mov r8 r4, mov r9 r1, movi r0 0, st64 r1 0 r0, st64 r1 8 r0,
    st64 r1 16 r0]) (.loop (.seq (.ops [mov r1 r9, mov r2 r6, mov r3 r7]) (.seq (.call fMulAdd) (.ops [addi r6 24, addi r7 24, addi r8 (-1)])))
    ⟨.ne, r8, .imm 0⟩) := rfl

/-- **`dot`**: the sum of the products of the `count` pairs of elements, canonical, at `d`, and no byte changed outside its 24. -/
theorem stepOk_dot (E : Env) {fs : List Code} (F : HasField fs) (hf : fs[fDotExt]? = some (dotExtF fMulAdd)) (d a b count : Nat) :
    StepOk E fs (.dot d a b count) := by
  intro _ D s n t h _ pre
  obtain ⟨c1, c31, hd, hel⟩ := pre
  obtain ⟨s1, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, e1⟩ := exec_ops h1 (fun _ e => by cases e)
  have m1 : s1.mem = s.mem := by rw [e1]; asm []
  have q1 : s1.enter.reg 1 = adr d := by rw [enter_reg _ _ (by decide), e1]; asm []
  have q2 : s1.enter.reg 2 = adr a := by rw [enter_reg _ _ (by decide), e1]; asm []
  have q3 : s1.enter.reg 3 = adr b := by rw [enter_reg _ _ (by decide), e1]; asm []
  have q4 : s1.enter.reg 4 = adr count := by rw [enter_reg _ _ (by decide), e1]; asm [sext_ofNat (n := count) (by omega)]
  have qm : s1.enter.mem = s.mem := by rw [enter_mem, m1]
  clear e1 h1
  obtain ⟨d', body, m, o, rfl, hb, hr, -, rfl⟩ := exec_call h2
  rw [hf] at hb
  cases hb
  obtain ⟨t', rfl⟩ := hr.straight rfl
  have hx : Exec fs d' (dotExtF fMulAdd) s1.enter m t' := hr
  rw [dotExtF_eq] at hx
  obtain ⟨u0, k1, k2, hu0, hl, -⟩ := exec_seq hx
  obtain ⟨-, eu0⟩ := exec_ops hu0 (fun _ e => by cases e)
  have u6 : u0.reg 6 = adr (a + 24 * 0) := by rw [eu0]; asm [q2, Nat.add_zero]
  have u7 : u0.reg 7 = adr (b + 24 * 0) := by rw [eu0]; asm [q3, Nat.add_zero]
  have u8 : u0.reg 8 = adr count := by rw [eu0]; asm [q4]
  have u9 : u0.reg 9 = adr d := by rw [eu0]; asm [q1]
  have um : u0.mem.byte = put64 (put64 (put64 s.mem.byte (adr d) 0) (adr d + 8) 0) (adr d + 16) 0 := by
    rw [eu0]; asm [q1, qm]
  clear eu0 hu0 hx
  let M := s.mem.byte
  let f : Nat → Ext := fun j => CommRingOps.mul (elt M (a + 24 * j)) (elt M (b + 24 * j))
  let I : St → Prop := fun u => ∃ k, k < count ∧ u.reg 9 = adr d ∧ u.reg 6 = adr (a + 24 * k) ∧ u.reg 7 = adr (b + 24 * k) ∧
    (u.reg 8).toNat = count - k ∧ Canon u.mem.byte (adr d) ∧ eltAt u.mem.byte (adr d) = sumTo f k ∧
    ∀ z, ¬ (z - adr d < 24) → u.mem.byte z = M z
  let Q : St → Prop := fun u => Canon u.mem.byte (adr d) ∧ eltAt u.mem.byte (adr d) = sumTo f count ∧
    ∀ z, ¬ (z - adr d < 24) → u.mem.byte z = M z
  have I0 : I u0 := by
    obtain ⟨fr, cz, ez⟩ := put3_elt M (adr d) 0 (.inl rfl)
    refine ⟨0, by omega, u9, u6, u7, by rw [u8, toNat_adr (by omega), Nat.sub_zero], by rw [um]; exact cz, by rw [um, ez, ofWords_v0]; rfl,
      fun z hz => by rw [um]; exact fr z hz⟩
  have step : ∀ u m v, I u → Exec fs d' (.seq (.ops [mov r1 r9, mov r2 r6, mov r3 r7])
      (.seq (.call fMulAdd) (.ops [addi r6 24, addi r7 24, addi r8 (-1)]))) u m v →
      (Cond.holds ⟨.ne, r8, .imm 0⟩ v = false → Q v) ∧ (Cond.holds ⟨.ne, r8, .imm 0⟩ v = true → I v) := by
    intro u m' v ⟨k, hk, r9, r6, r7, r8, cd, ed, fr⟩ hb
    obtain ⟨w, _, _, hw, hb2, -⟩ := exec_seq hb
    obtain ⟨-, ew⟩ := exec_ops hw (fun _ e => by cases e)
    obtain ⟨w', _, _, hc, hw3, -⟩ := exec_seq hb2
    obtain ⟨-, ev⟩ := exec_ops hw3 (fun _ e => by cases e)
    have w1 : w.reg 1 = adr d := by rw [ew]; asm [r9]
    have w2 : w.reg 2 = adr (a + 24 * k) := by rw [ew]; asm [r6]
    have w3 : w.reg 3 = adr (b + 24 * k) := by rw [ew]; asm [r7]
    have wm : w.mem = u.mem := by rw [ew]; asm []
    have w6 : w.reg 6 = u.reg 6 := by rw [ew]; asm []
    have w7 : w.reg 7 = u.reg 7 := by rw [ew]; asm []
    have w8 : w.reg 8 = u.reg 8 := by rw [ew]; asm []
    have w9 : w.reg 9 = u.reg 9 := by rw [ew]; asm []
    clear ew hw
    obtain ⟨oa, ob, ca, cb, sa, sb⟩ := hel k hk
    have sA : Sep (adr (a + 24 * k)) (adr d) := sep_of oa hd (sepN_symm sa)
    have sB : Sep (adr (b + 24 * k)) (adr d) := sep_of ob hd (sepN_symm sb)
    have kA := elt_kept fr sA
    have kB := elt_kept fr sB
    have := call_op F .mulAdd hc (by rw [wm, w2]; exact kA.2 ca) (by rw [wm, w3]; exact kB.2 cb) (fun _ => by rw [wm, w1]; exact cd)
      (.inr (by rw [w1, w2]; exact sA)) (.inr (by rw [w1, w3]; exact sB))
    rw [w1, w2, w3, wm] at this
    obtain ⟨c', v', k', -, -, regs⟩ := this
    have vm : v.mem = w'.mem := by rw [ev]; asm []
    have v6 : v.reg 6 = adr (a + 24 * (k + 1)) := by
      rw [ev]; asm []; rw [regs 6 (by decide), w6, r6, adr_step]
    have v7 : v.reg 7 = adr (b + 24 * (k + 1)) := by
      rw [ev]; asm []; rw [regs 7 (by decide), w7, r7, adr_step]
    have v8 : (v.reg 8).toNat = count - k - 1 := by
      have e : v.reg 8 = u.reg 8 + 0xffffffffffffffff := by rw [ev]; asm []; rw [regs 8 (by decide), w8]
      rw [e, toNat_dec (by omega), r8]
    have v9 : v.reg 9 = adr d := by rw [ev]; asm []; rw [regs 9 (by decide), w9, r9]
    clear ev hw3
    have val : eltAt v.mem.byte (adr d) = sumTo f (k + 1) := by
      rw [vm, v', ed, kA.1, kB.1]; rfl
    have frv : ∀ z, ¬ (z - adr d < 24) → v.mem.byte z = M z := fun z hz => by rw [vm, k' z hz]; exact fr z hz
    rw [holds_ne0r]
    refine ⟨fun hc0 => ?_, fun hc1 => ?_⟩
    · have z : v.reg 8 = 0 := by simpa using hc0
      have : count - k - 1 = 0 := by rw [← v8, z]; rfl
      have hk1 : k + 1 = count := by omega
      refine ⟨by rw [vm]; exact c', by rw [val, hk1], frv⟩
    · have z : v.reg 8 ≠ 0 := by simpa using hc1
      have : count - k - 1 ≠ 0 := fun e => z (UInt64.toNat_inj.mp (by rw [v8, e]; rfl))
      exact ⟨k + 1, by omega, v9, v6, v7, by rw [v8]; omega, by rw [vm]; exact c', val, frv⟩
  obtain ⟨cq, eq, fq⟩ := loop_inv I Q step _ _ _ hl I0
  show canonAt (s1.leave t').mem.byte d ∧ elt (s1.leave t').mem.byte d = sumTo f count ∧ Keeps M (s1.leave t').mem.byte (Within d 24)
  rw [leave_mem]
  exact ⟨cq, eq, fun z _ hz => fq z (by rwa [within_iff d 24 z (by decide)] at hz)⟩

/-! ## The stack frame -/

theorem heap_apart8 {y S : UInt64} (hS : S.toNat + 8 ≤ y.toNat) : ¬ (y - S < 8) := by
  rw [UInt64.lt_iff_toNat_lt, sub_toNat]
  simp only [UInt64.reduceToNat]
  split <;> omega

/-- A byte of a word below the heap is in the stack. -/
theorem stack_byte {z S : UInt64} (hS1 : 0x200000000 ≤ S.toNat) (hS2 : S.toNat + 8 ≤ 0x300000000) (h : z - S < 8) : InStack z := by
  rw [UInt64.lt_iff_toNat_lt, sub_toNat] at h
  simp only [UInt64.reduceToNat] at h
  have := z.toNat_lt
  unfold InStack
  split at h <;> omega

/-- The bytes of an element in the heap, past a word stored below it. -/
theorem heap_word (b : Bytes) {S : UInt64} (v : UInt64) {A : Nat} (hA : Ok24 A) (hS : S.toNat + 8 ≤ 0x300000000) :
    ∀ i, i < 6 → ∀ j, j < 4 → b (adr A + cOf i + j) = put64 b S v (adr A + cOf i + j) := by
  intro i hi j hj
  unfold Ok24 at hA
  have hA' : (adr A).toNat = A := toNat_adr (by omega)
  refine (put64_apart b (heap_apart8 ?_)).symm
  rw [word_byte (adr A) (by rw [hA']; omega) i hi j hj, hA']
  omega

theorem heap_elt (b : Bytes) {S : UInt64} (v : UInt64) {A : Nat} (hA : Ok24 A) (hS : S.toNat + 8 ≤ 0x300000000) :
    eltAt (put64 b S v) (adr A) = eltAt b (adr A) ∧ (Canon b (adr A) → Canon (put64 b S v) (adr A)) :=
  ⟨(eltAt_congr (heap_word b v hA hS)).symm, canon_congr (heap_word b v hA hS)⟩

theorem sub8 {f : UInt64} (h : 8 ≤ f.toNat) : (f + 18446744073709551608).toNat = f.toNat - 8 := by
  rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; have := f.toNat_lt; omega

theorem sub16 {f : UInt64} (h : 16 ≤ f.toNat) : (f + 18446744073709551600).toNat = f.toNat - 16 := by
  rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; have := f.toNat_lt; omega

theorem exec_unless {fs : List Code} {D n : Nat} {c : Cond} {b : Code} {s t : St} (h : Exec fs D (.unless c b) s n t) :
    (c.holds s = true ∧ t = s) ∨ (c.holds s = false ∧ ∃ m, Exec fs D b s m t) := by
  cases h with
  | skip hc => exact .inl ⟨hc, rfl⟩
  | enter hc hb => exact .inr ⟨hc, _, hb⟩

theorem holds_eq0r (r : Reg) (u : St) : Cond.holds ⟨.eq, r, .imm 0⟩ u = (u.reg r == 0) := by
  simp [Cond.holds, Src.val, evalJcc64, show sext32To64 0 = 0 by decide]

theorem andi_next (d : Reg) (i : Int32) (s : St) : step (andi d i) s = s.set d (s.reg d &&& sext32To64 i) := (rfl)

theorem toNat_addw {x y : UInt64} (h : x.toNat + y.toNat < 2 ^ 64) : (x + y).toNat = x.toNat + y.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

/-! ## Six words of 32 bits at an element -/

/-- Six words stored at the words of the element at `A`. -/
def put6 (b : Bytes) (A : UInt64) (w : Nat → UInt64) : Bytes :=
  put32 (put32 (put32 (put32 (put32 (put32 b (A + cOf 0) (w 0)) (A + cOf 1) (w 1)) (A + cOf 2) (w 2)) (A + cOf 3) (w 3))
    (A + cOf 4) (w 4)) (A + cOf 5) (w 5)

theorem put6_out (b : Bytes) (A : UInt64) (w : Nat → UInt64) (z : UInt64) (hz : ¬ (z - A < 24)) : put6 b A w z = b z := by
  unfold put6
  rw [put32_apart _ (out_far (cOf_le 5) hz), put32_apart _ (out_far (cOf_le 4) hz), put32_apart _ (out_far (cOf_le 3) hz),
    put32_apart _ (out_far (cOf_le 2) hz), put32_apart _ (out_far (cOf_le 1) hz), put32_apart _ (out_far (cOf_le 0) hz)]

theorem put6_word (b : Bytes) (A : UInt64) (w : Nat → UInt64) (l : Nat) (hl : l < 6) :
    get32 (put6 b A w) (A + cOf l) = w l &&& 0xffffffff := by
  unfold put6
  have far (j : Nat) (hj : j < 6) (hne : j ≠ l) {b' : Bytes} {v : UInt64} :
      get32 (put32 b' (A + cOf j) v) (A + cOf l) = get32 b' (A + cOf l) :=
    get32_put32_far (cOf_far A j l hj hl hne)
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [far 5 (by decide) (by decide), far 4 (by decide) (by decide), far 3 (by decide) (by decide), far 2 (by decide) (by decide),
      far 1 (by decide) (by decide), get32_put32]
  · rw [far 5 (by decide) (by decide), far 4 (by decide) (by decide), far 3 (by decide) (by decide), far 2 (by decide) (by decide),
      get32_put32]
  · rw [far 5 (by decide) (by decide), far 4 (by decide) (by decide), far 3 (by decide) (by decide), get32_put32]
  · rw [far 5 (by decide) (by decide), far 4 (by decide) (by decide), get32_put32]
  · rw [far 5 (by decide) (by decide), get32_put32]
  · rw [get32_put32]

/-- Six residues stored are the canonical element of them. -/
theorem put6_elt (b : Bytes) (A : UInt64) (w : Nat → UInt64) (hw : ∀ l, l < 6 → (w l).toNat < p) :
    Canon (put6 b A w) A ∧ eltAt (put6 b A w) A = ofWords (fun l => (w l).toNat) := by
  have e : ∀ l, l < 6 → wd (put6 b A w) A l = (w l).toNat := fun l hl => by
    unfold wd; rw [put6_word b A w l hl, and_low _ (by have := hw l hl; rw [p_eq] at this; omega)]
  exact ⟨fun l hl => by rw [e l hl]; exact hw l hl, ofWords_congr fun l hl => by rw [e l hl]⟩

/-! ## Sums of words -/

def bsum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bsum g k + g k

theorem bsum_le (g : Nat → Nat) (c N : Nat) (hg : ∀ j, j < N → g j ≤ c) : ∀ k, k ≤ N → bsum g k ≤ k * c
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have h1 := bsum_le g c N hg k (by omega)
    have h2 := hg k (by omega)
    show bsum g k + g k ≤ (k + 1) * c
    rw [Nat.succ_mul]
    omega

theorem bsum_stable (g : Nat → Nat) (K : Nat) (hg : ∀ j, K ≤ j → g j = 0) : ∀ d, bsum g (K + d) = bsum g K
  | 0 => rfl
  | d + 1 => by
    show bsum g (K + d) + g (K + d) = _
    rw [bsum_stable g K hg d, hg _ (by omega), Nat.add_zero]

theorem sumTo_ofWords (g : Nat → Nat → Nat) : ∀ n, sumTo (fun j => ofWords (g j)) n = ofWords (fun l => bsum (fun j => g j l) n)
  | 0 => ofWords_zero.symm
  | n + 1 => by
    show CommRingOps.add (sumTo (fun j => ofWords (g j)) n) (ofWords (g n)) = _
    rw [sumTo_ofWords g n, ofWords_add]
    rfl

/-! ## `word` -/

/-- The six registers `wordF` sums in. -/
def accR : Nat → Reg
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 7
  | _ => 8

def wordAdds : List Insn := [ld32 r9 r3 0, add r0 r9, ld32 r9 r3 4, add r1 r9, ld32 r9 r3 8, add r2 r9, ld32 r9 r3 12, add r6 r9,
  ld32 r9 r3 16, add r7 r9, ld32 r9 r3 20, add r8 r9]

def wordEnd : List Insn := [ld64 r9 fp (-8), modp r0, st32 r9 0 r0, modp r1, st32 r9 4 r1, modp r2, st32 r9 8 r2, modp r6, st32 r9 12 r6,
  modp r7, st32 r9 16 r7, modp r8, st32 r9 20 r8]

theorem wordF_eq : wordF = .seq (.ops [st64 fp (-8) r1, ld64 r4 r2 0, movi r0 0, movi r1 0, movi r2 0, movi r6 0, movi r7 0, movi r8 0])
    (.seq (.unless ⟨.eq, r4, .imm 0⟩ (.loop (.seq (.ops [mov r9 r4, andi r9 1])
      (.seq (.unless ⟨.eq, r9, .imm 0⟩ (.ops wordAdds)) (.ops [rsh r4 1, addi r3 24]))) ⟨.ne, r4, .imm 0⟩))
    (.ops wordEnd)) := rfl

theorem run_acc (is : List Insn) (u : St) (h : ∀ l, l < 6 → is.all (fun i => i.dst != some (accR l)) = true) :
    ∀ l, l < 6 → (run is u).reg (accR l) = u.reg (accR l) := fun l hl => run_reg _ is u (h l hl)

theorem wordAdds_acc (u : St) : ∀ l, l < 6 → (run wordAdds u).reg (accR l) = u.reg (accR l) + get32 u.mem.byte (u.reg 3 + cOf l) := by
  intro l hl
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    asm [wordAdds, accR, cOf, ld32]

/-- **`word`**: the sum of the powers at `powers + 24 j` over the set bits `j` of the word at `a`, canonical, at `d`, and no byte changed
outside its 24 and the stack. -/
theorem stepOk_word (E : Env) {fs : List Code} (hf : fs[fWord]? = some wordF) (d a powers : Nat) : StepOk E fs (.word d a powers) := by
  intro _ D s n t h ctx pre
  obtain ⟨hd, ha8, ha3, hpw⟩ := pre
  obtain ⟨-, cf1, cf2⟩ := ctx
  have cf1' : 0x200000000 ≤ (s.reg 10).toNat := cf1
  have cf2' : (s.reg 10).toNat + 4096 * 64 ≤ 0x300000000 := cf2
  clear cf1 cf2
  obtain ⟨s1, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, e1⟩ := exec_ops h1 (fun _ e => by cases e)
  have m1 : s1.mem = s.mem := by rw [e1]; asm []
  have q1 : s1.enter.reg 1 = adr d := by rw [enter_reg _ _ (by decide), e1]; asm []
  have q2 : s1.enter.reg 2 = adr a := by rw [enter_reg _ _ (by decide), e1]; asm []
  have q3 : s1.enter.reg 3 = adr powers := by rw [enter_reg _ _ (by decide), e1]; asm []
  have q10 : s1.reg 10 = s.reg 10 := by rw [e1]; asm []
  have qf : (s1.enter.reg 10).toNat = (s.reg 10).toNat + 4096 := by
    have := fp_enter (s := s1) (by rw [show s1.reg fp = s.reg 10 from q10]; omega)
    rw [show s1.reg fp = s.reg 10 from q10] at this
    exact this
  have qm : s1.enter.mem = s.mem := by rw [enter_mem, m1]
  clear e1 h1
  obtain ⟨d', body, m, o, rfl, hb, hr, -, rfl⟩ := exec_call h2
  rw [hf] at hb
  cases hb
  obtain ⟨t', rfl⟩ := hr.straight rfl
  have hx : Exec fs d' wordF s1.enter m t' := hr
  rw [wordF_eq] at hx
  obtain ⟨u0, _, _, hu0, hrest, -⟩ := exec_seq hx
  obtain ⟨-, eu0⟩ := exec_ops hu0 (fun _ e => by cases e)
  obtain ⟨v, _, _, hun, hend, -⟩ := exec_seq hrest
  obtain ⟨-, ev⟩ := exec_ops hend (fun _ e => by cases e)
  clear hx hrest hu0 hend hr h2 h
  -- the frame's word
  obtain ⟨S, hS⟩ : ∃ S, S = s1.enter.reg 10 + 18446744073709551608 := ⟨_, rfl⟩
  have hSn : S.toNat = (s.reg 10).toNat + 4088 := by rw [hS, sub8 (by omega), qf]; omega
  have hS8 : S.toNat + 8 ≤ 0x300000000 := by omega
  have um : u0.mem.byte = put64 s.mem.byte S (adr d) := by rw [eu0, hS]; asm [qm, q1]
  have u4 : u0.reg 4 = get64 s.mem.byte (adr a) := by
    have : u0.reg 4 = get64 (put64 s.mem.byte S (adr d)) (adr a) := by rw [eu0, hS]; asm [qm, q1, q2]
    rw [this]
    refine get64_put64_far fun i hi => heap_apart8 ?_
    have hi' := UInt64.lt_iff_toNat_lt.mp hi
    simp only [UInt64.reduceToNat] at hi'
    rw [UInt64.toNat_add, toNat_adr (by omega)]
    omega
  have u3 : u0.reg 3 = adr (powers + 24 * 0) := by rw [eu0]; asm [q3, Nat.add_zero]
  have u10 : u0.reg 10 = s1.enter.reg 10 := by rw [eu0]; asm []
  have uacc : ∀ l, l < 6 → u0.reg (accR l) = 0 := by
    intro l hl
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [eu0]; asm [accR])
  clear eu0
  show canonAt (s1.leave t').mem.byte d ∧ elt (s1.leave t').mem.byte d = sumTo (fun j => if (get64 s.mem.byte (adr a)).toNat.testBit j
    then elt s.mem.byte (powers + 24 * j) else CommRingOps.zero) 64 ∧ Keeps s.mem.byte (s1.leave t').mem.byte (Within d 24)
  rw [leave_mem]
  -- what the loop sums
  generalize hW : (get64 s.mem.byte (adr a)).toNat = W at u4 ⊢
  have hW64 : W < 2 ^ 64 := by rw [← hW]; exact UInt64.toNat_lt _
  let g : Nat → Nat → Nat := fun l j => if W.testBit j then wd s.mem.byte (adr (powers + 24 * j)) l else 0
  have gle : ∀ l, l < 6 → ∀ j, j < 64 → g l j ≤ 2013265920 := by
    intro l hl j hj
    show (if W.testBit j then _ else 0) ≤ _
    split
    · have := (hpw j hj).2 l hl; rw [p_eq] at this; omega
    · exact Nat.zero_le _
  let B := put64 s.mem.byte S (adr d)
  have hwd : ∀ j, j < 64 → ∀ l, l < 6 → wd B (adr (powers + 24 * j)) l = wd s.mem.byte (adr (powers + 24 * j)) l := by
    intro j hj l hl
    unfold wd
    exact congrArg UInt64.toNat (get32_congr fun i hi => heap_word s.mem.byte (adr d) (hpw j hj).1 hS8 l hl i hi).symm
  let R : St → Prop := fun v => ∃ K, K ≤ 64 ∧ W / 2 ^ K = 0 ∧ (∀ l, l < 6 → (v.reg (accR l)).toNat = bsum (g l) K) ∧
    v.mem.byte = B ∧ v.reg 10 = s1.enter.reg 10
  let I : St → Prop := fun u => ∃ k, k < 64 ∧ W / 2 ^ k ≠ 0 ∧ (u.reg 4).toNat = W / 2 ^ k ∧ u.reg 3 = adr (powers + 24 * k) ∧
    (∀ l, l < 6 → (u.reg (accR l)).toNat = bsum (g l) k) ∧ u.mem.byte = B ∧ u.reg 10 = s1.enter.reg 10
  have step : ∀ u m v, I u → Exec fs d' (.seq (.ops [mov r9 r4, andi r9 1])
      (.seq (.unless ⟨.eq, r9, .imm 0⟩ (.ops wordAdds)) (.ops [rsh r4 1, addi r3 24]))) u m v →
      (Cond.holds ⟨.ne, r4, .imm 0⟩ v = false → R v) ∧ (Cond.holds ⟨.ne, r4, .imm 0⟩ v = true → I v) := by
    intro u m' v ⟨k, hk, hWk, hr4, hr3, racc, rm, hr10⟩ hb
    obtain ⟨w1, _, _, hw1, hb2, -⟩ := exec_seq hb
    obtain ⟨-, ew1⟩ := exec_ops hw1 (fun _ e => by cases e)
    obtain ⟨w2, _, _, hw2, hv, -⟩ := exec_seq hb2
    obtain ⟨-, ev⟩ := exec_ops hv (fun _ e => by cases e)
    have a9 : w1.reg 9 = u.reg 4 &&& 1 := by rw [ew1]; asm [andi_next]
    have a3 : w1.reg 3 = u.reg 3 := by rw [ew1]; asm [andi_next]
    have a4 : w1.reg 4 = u.reg 4 := by rw [ew1]; asm [andi_next]
    have a10 : w1.reg 10 = u.reg 10 := by rw [ew1]; asm [andi_next]
    have am : w1.mem = u.mem := by rw [ew1]; asm [andi_next]
    have aacc := run_acc [mov r9 r4, andi r9 1] u (by decide)
    rw [← ew1] at aacc
    clear ew1 hw1 hb hb2
    have bit : ((u.reg 4 &&& 1).toNat = 0 ↔ W.testBit k = false) := by
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod, hr4, Nat.testBit_eq_decide_div_mod_eq]
      have := Nat.mod_lt (W / 2 ^ k) (show 0 < 2 by decide)
      constructor
      · intro e; simp only [decide_eq_false_iff_not]; omega
      · intro e; simp only [decide_eq_false_iff_not] at e; omega
    -- after the sum of the round
    have w2s : w2.reg 3 = u.reg 3 ∧ w2.reg 4 = u.reg 4 ∧ w2.reg 10 = u.reg 10 ∧ w2.mem = u.mem ∧
        ∀ l, l < 6 → (w2.reg (accR l)).toNat = bsum (g l) (k + 1) := by
      rcases exec_unless hw2 with ⟨hc, rfl⟩ | ⟨hc, m2, hadd⟩
      · rw [holds_eq0r, a9] at hc
        have z : (u.reg 4 &&& 1) = 0 := by simpa using hc
        have nb := bit.mp (by rw [z]; rfl)
        refine ⟨a3, a4, a10, am, fun l hl => ?_⟩
        rw [aacc l hl, racc l hl]
        show bsum (g l) k = bsum (g l) k + (if W.testBit k then _ else 0)
        rw [nb]
        rfl
      · rw [holds_eq0r, a9] at hc
        have z : (u.reg 4 &&& 1) ≠ 0 := by simpa using hc
        have nb : W.testBit k = true := by
          cases e : W.testBit k
          · exact absurd (UInt64.toNat_inj.mp ((bit.mpr e).trans rfl)) z
          · rfl
        obtain ⟨-, ea⟩ := exec_ops hadd (fun _ e => by cases e)
        rw [ea]
        have k3 : (run wordAdds w1).reg 3 = w1.reg 3 := by asm [wordAdds, ld32]
        have k4 : (run wordAdds w1).reg 4 = w1.reg 4 := by asm [wordAdds, ld32]
        have k10 : (run wordAdds w1).reg 10 = w1.reg 10 := by asm [wordAdds, ld32]
        have km : (run wordAdds w1).mem = w1.mem := by asm [wordAdds, ld32]
        refine ⟨k3.trans a3, k4.trans a4, k10.trans a10, km.trans am, fun l hl => ?_⟩
        rw [wordAdds_acc w1 l hl, aacc l hl, a3, am, rm, hr3]
        have rd : (get32 B (adr (powers + 24 * k) + cOf l)).toNat = wd s.mem.byte (adr (powers + 24 * k)) l :=
          hwd k hk l hl
        have hb1 := bsum_le (g l) 2013265920 64 (gle l hl) k (by omega)
        have hlt : (get32 B (adr (powers + 24 * k) + cOf l)).toNat < 2013265921 := by
          rw [rd]; have := (hpw k hk).2 l hl; rw [p_eq] at this; exact this
        rw [toNat_addw (by rw [racc l hl]; omega), racc l hl, rd]
        show _ = bsum (g l) k + (if W.testBit k then _ else 0)
        rw [nb]
        rfl
    obtain ⟨b3, b4, b10, bm, bacc⟩ := w2s
    have v4 : (v.reg 4).toNat = W / 2 ^ (k + 1) := by
      have : v.reg 4 = w2.reg 4 >>> 1 := by rw [ev]; asm [rsh_next]
      rw [this, UInt64.toNat_shiftRight, b4, hr4, Nat.shiftRight_eq_div_pow]
      simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.pow_one]
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have v3 : v.reg 3 = adr (powers + 24 * (k + 1)) := by
      rw [ev]; asm []; rw [b3, hr3, adr_step]
    have v10 : v.reg 10 = s1.enter.reg 10 := by rw [ev]; asm []; rw [b10, hr10]
    have vm : v.mem.byte = B := by rw [ev]; asm []; rw [bm, rm]
    have vacc := run_acc [rsh r4 1, addi r3 24] w2 (by decide)
    rw [← ev] at vacc
    rw [holds_ne0r]
    refine ⟨fun hc0 => ?_, fun hc1 => ?_⟩
    · have z : v.reg 4 = 0 := by simpa using hc0
      refine ⟨k + 1, by omega, by rw [← v4, z]; rfl, fun l hl => by rw [vacc l hl, bacc l hl], vm, v10⟩
    · have z : v.reg 4 ≠ 0 := by simpa using hc1
      have nz : W / 2 ^ (k + 1) ≠ 0 := fun e => z (UInt64.toNat_inj.mp (by rw [v4, e]; rfl))
      have hk1 : k + 1 < 64 := by
        refine Nat.lt_of_not_le fun hge => nz (Nat.div_eq_of_lt ?_)
        exact Nat.lt_of_lt_of_le hW64 (Nat.pow_le_pow_right (by decide) hge)
      exact ⟨k + 1, hk1, nz, v4, v3, fun l hl => by rw [vacc l hl, bacc l hl], vm, v10⟩
  have hR : R v := by
    rcases exec_unless hun with ⟨hc, ev0⟩ | ⟨hc, ml, hl⟩
    · rw [holds_eq0r] at hc
      have z : u0.reg 4 = 0 := by simpa using hc
      have : W = 0 := by rw [← hW, ← u4, z]; rfl
      rw [ev0]
      refine ⟨0, by omega, by simp [this], fun l hl => by rw [uacc l hl]; rfl, um, u10⟩
    · rw [holds_eq0r] at hc
      have z : u0.reg 4 ≠ 0 := by simpa using hc
      have : W ≠ 0 := fun e => z (by rw [u4]; exact UInt64.toNat_inj.mp (by rw [hW, e]; rfl))
      exact loop_inv I R step _ _ _ hl ⟨0, by omega, by rw [Nat.pow_zero, Nat.div_one]; exact this,
        by rw [u4, hW, Nat.pow_zero, Nat.div_one], u3,
        fun l hl => by rw [uacc l hl]; rfl, um, u10⟩
  obtain ⟨K, hK, hWK, vacc, vm, v10⟩ := hR
  -- the six words stored
  have tm : t'.mem.byte = put6 B (adr d) (fun l => v.reg (accR l) % 2013265921) := by
    have hB : get64 B S = adr d := get64_put64 _ _ _
    rw [ev]; asm [wordEnd, put6, accR, cOf, st32, modp_next, vm, v10, ← hS, hB]
  have stable : ∀ l, l < 6 → bsum (g l) 64 = bsum (g l) K := by
    intro l hl
    have := bsum_stable (g l) K (fun j hj => by
      show (if W.testBit j then _ else 0) = 0
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_of_div_eq_zero (Nat.two_pow_pos K) hWK)
        (Nat.pow_le_pow_right (by decide) hj))]
      rfl) (64 - K)
    rwa [Nat.add_sub_cancel' hK] at this
  have hw : ∀ l, l < 6 → (v.reg (accR l) % 2013265921).toNat < p := fun l _ => by
    rw [UInt64.toNat_mod, show (2013265921 : UInt64).toNat = 2013265921 from rfl, p_eq]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨tc, te⟩ := put6_elt B (adr d) _ hw
  rw [tm]
  refine ⟨tc, ?_, fun z hz hw' => ?_⟩
  · show eltAt _ (adr d) = _
    rw [te]
    have e2 : sumTo (fun j => if W.testBit j then elt s.mem.byte (powers + 24 * j) else CommRingOps.zero) 64 =
        sumTo (fun j => ofWords (fun l => g l j)) 64 := by
      refine sumTo_congr 64 fun j _ => ?_
      show _ = ofWords (fun l => if W.testBit j then _ else 0)
      cases W.testBit j
      · exact ofWords_zero.symm
      · rfl
    rw [e2, sumTo_ofWords]
    refine ofWords_congr fun l hl => ?_
    rw [UInt64.toNat_mod, show (2013265921 : UInt64).toNat = 2013265921 from rfl, vacc l hl, ← stable l hl, p_eq, Nat.mod_mod]
  · rw [within_iff d 24 z (by decide)] at hw'
    rw [put6_out _ _ _ z hw']
    exact put64_apart _ fun h => hz (stack_byte (by omega) hS8 h)

#assert_std_axioms SolanaLift.LastProof.stepOk_dot SolanaLift.LastProof.stepOk_word

end SolanaLift.LastProof
