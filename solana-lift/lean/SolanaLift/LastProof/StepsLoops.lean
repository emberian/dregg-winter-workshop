-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Steps
import SolanaLift.LastProof.Wired

/-!
# `SolanaLift.LastProof.StepsLoops` — the contracts of the steps whose functions loop

The steps that call a function with a loop, read through an invariant of its rounds (`loop_inv`), each call of the field's functions
by `call_op`:

* `stepOk_dot`: `dotExtF` leaves at `d` the sum of the `count` products of the elements at `a + 24 j` and `b + 24 j`.
* `stepOk_word`: `wordF` leaves at `d` the sum of the elements at `powers + 24 j` over the set bits `j` of the word at `a`; its six sums
  stay below `64 p` in registers and are reduced once.
* `stepOk_eqTable`, `stepOk_monomials`: `tableF` doubles the table at `t` once for each coordinate at `x` (`progTab`), which is
  `eq(x, ·)` (`progTab_true`) or the monomials (`progTab_false`). Its two words in the frame are apart from the heap.

Each changes no byte outside its result and the stack.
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

theorem adr_plus (x y : Nat) : adr (x + y) = adr x + adr y := UInt64.ofNat_add x y

theorem adr_step (x k : Nat) : adr (x + 24 * k) + 24 = adr (x + 24 * (k + 1)) := by
  rw [show x + 24 * (k + 1) = x + 24 * k + 24 by omega, adr_plus (x + 24 * k) 24]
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

/-! ## The tables of `eq(x, ·)` and of the monomials: what they are -/

/-- Entry `y` of a round of the coordinate `x`: `y (1 - x)` for `eq`, `y` for the monomials. -/
def lowOf (eq : Bool) (x y : Ext) : Ext := if eq then CommRingOps.sub y (CommRingOps.mul y x) else y

/-- The table `tableF` makes round by round: round `i` doubles it, the new half the old one times coordinate `i`. -/
def progTab (eq : Bool) (X : Nat → Ext) : Nat → Nat → Ext
  | 0, _ => CommRingOps.one
  | i + 1, j => if j < 2 ^ i then lowOf eq (X i) (progTab eq X i j) else CommRingOps.mul (progTab eq X i (j - 2 ^ i)) (X i)

theorem progTab_succ (eq : Bool) (X : Nat → Ext) (i j : Nat) : progTab eq X (i + 1) j =
    if j < 2 ^ i then lowOf eq (X i) (progTab eq X i j) else CommRingOps.mul (progTab eq X i (j - 2 ^ i)) (X i) := rfl

theorem pow_succ2 (n : Nat) : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n

theorem eqTab_snoc {R : Type} [LawfulCommRing R] (y : R) : ∀ (l : List R) (j : Nat), j < 2 ^ l.length →
    eqTab (l ++ [y]) j = CommRingOps.mul (eqTab l j) (CommRingOps.sub CommRingOps.one y) ∧
    eqTab (l ++ [y]) (2 ^ l.length + j) = CommRingOps.mul (eqTab l j) y
  | [], j, hj => by
    have : j = 0 := by rw [List.length_nil, Nat.pow_zero] at hj; omega
    subst this
    refine ⟨?_, ?_⟩
    · show CommRingOps.mul (if 0 % 2 = 1 then y else CommRingOps.sub CommRingOps.one y) CommRingOps.one =
        CommRingOps.mul CommRingOps.one (CommRingOps.sub CommRingOps.one y)
      rw [ite_eq_right (show ¬ (0 % 2 = 1) by decide), LawfulCommRing.mul_one, LawfulCommRing.one_mul]
    · show CommRingOps.mul (if (2 ^ 0 + 0) % 2 = 1 then y else CommRingOps.sub CommRingOps.one y) CommRingOps.one =
        CommRingOps.mul CommRingOps.one y
      rw [ite_eq_left (show (2 ^ 0 + 0) % 2 = 1 by decide), LawfulCommRing.mul_one, LawfulCommRing.one_mul]
  | r :: rs, j, hj => by
    have p2 := pow_succ2 rs.length
    have hj' : j / 2 < 2 ^ rs.length := by
      have : j < 2 ^ (rs.length + 1) := hj
      omega
    obtain ⟨ih1, ih2⟩ := eqTab_snoc y rs (j / 2) hj'
    have e1 : (2 ^ (rs.length + 1) + j) % 2 = j % 2 := by omega
    have e2 : (2 ^ (rs.length + 1) + j) / 2 = 2 ^ rs.length + j / 2 := by omega
    refine ⟨?_, ?_⟩
    · show CommRingOps.mul (if j % 2 = 1 then r else CommRingOps.sub CommRingOps.one r) (eqTab (rs ++ [y]) (j / 2)) =
        CommRingOps.mul (CommRingOps.mul (if j % 2 = 1 then r else CommRingOps.sub CommRingOps.one r) (eqTab rs (j / 2)))
          (CommRingOps.sub CommRingOps.one y)
      rw [ih1, LawfulCommRing.mul_assoc]
    · show CommRingOps.mul (if (2 ^ (rs.length + 1) + j) % 2 = 1 then r else CommRingOps.sub CommRingOps.one r)
          (eqTab (rs ++ [y]) ((2 ^ (rs.length + 1) + j) / 2)) =
        CommRingOps.mul (CommRingOps.mul (if j % 2 = 1 then r else CommRingOps.sub CommRingOps.one r) (eqTab rs (j / 2))) y
      rw [e1, e2, ih2, LawfulCommRing.mul_assoc]

theorem mono_snoc {E : Type} [LawfulIntegralDomain E] [DecidableEq E] (y : E) : ∀ (l : List E) (j : Nat), j < 2 ^ l.length →
    Opening.mono (l ++ [y]) j = Opening.mono l j ∧
    Opening.mono (l ++ [y]) (2 ^ l.length + j) = CommRingOps.mul (Opening.mono l j) y
  | [], j, hj => by
    have : j = 0 := by rw [List.length_nil, Nat.pow_zero] at hj; omega
    subst this
    refine ⟨?_, ?_⟩
    · show CommRingOps.mul (if 0 % 2 = 1 then y else CommRingOps.one) CommRingOps.one = CommRingOps.one
      rw [ite_eq_right (show ¬ (0 % 2 = 1) by decide), LawfulCommRing.mul_one]
    · show CommRingOps.mul (if (2 ^ 0 + 0) % 2 = 1 then y else CommRingOps.one) CommRingOps.one =
        CommRingOps.mul CommRingOps.one y
      rw [ite_eq_left (show (2 ^ 0 + 0) % 2 = 1 by decide), LawfulCommRing.mul_one, LawfulCommRing.one_mul]
  | r :: rs, j, hj => by
    have p2 := pow_succ2 rs.length
    have hj' : j / 2 < 2 ^ rs.length := by
      have : j < 2 ^ (rs.length + 1) := hj
      omega
    obtain ⟨ih1, ih2⟩ := mono_snoc y rs (j / 2) hj'
    have e1 : (2 ^ (rs.length + 1) + j) % 2 = j % 2 := by omega
    have e2 : (2 ^ (rs.length + 1) + j) / 2 = 2 ^ rs.length + j / 2 := by omega
    refine ⟨?_, ?_⟩
    · show CommRingOps.mul (if j % 2 = 1 then r else CommRingOps.one) (Opening.mono (rs ++ [y]) (j / 2)) =
        CommRingOps.mul (if j % 2 = 1 then r else CommRingOps.one) (Opening.mono rs (j / 2))
      rw [ih1]
    · show CommRingOps.mul (if (2 ^ (rs.length + 1) + j) % 2 = 1 then r else CommRingOps.one)
          (Opening.mono (rs ++ [y]) ((2 ^ (rs.length + 1) + j) / 2)) =
        CommRingOps.mul (CommRingOps.mul (if j % 2 = 1 then r else CommRingOps.one) (Opening.mono rs (j / 2))) y
      rw [e1, e2, ih2, LawfulCommRing.mul_assoc]

/-- With `eq`, the table is `eq(x, ·)`. -/
theorem progTab_true (X : Nat → Ext) : ∀ n j, j < 2 ^ n → progTab true X n j = eqTab ((List.range n).map X) j
  | 0, j, hj => by
    have : j = 0 := by rw [Nat.pow_zero] at hj; omega
    subst this
    rfl
  | n + 1, j, hj => by
    have hlen : ((List.range n).map X).length = n := by simp
    rw [List.range_succ, List.map_append, List.map_singleton, progTab_succ]
    by_cases h : j < 2 ^ n
    · rw [(eqTab_snoc (X n) ((List.range n).map X) j (by rw [hlen]; exact h)).1, ← progTab_true X n j h, ite_eq_left h]
      show CommRingOps.sub (progTab true X n j) (CommRingOps.mul (progTab true X n j) (X n)) = _
      rw [LawfulCommRing.mul_sub, LawfulCommRing.mul_one]
      try rfl
    · have h2 : j - 2 ^ n < 2 ^ n := by have := pow_succ2 n; omega
      have s2 := (eqTab_snoc (X n) ((List.range n).map X) (j - 2 ^ n) (by rw [hlen]; exact h2)).2
      rw [hlen, Nat.add_sub_cancel' (Nat.le_of_not_lt h)] at s2
      rw [s2, ← progTab_true X n _ h2, ite_eq_right h]
      try rfl

/-- Without, the monomials. -/
theorem progTab_false (X : Nat → Ext) : ∀ n j, j < 2 ^ n → progTab false X n j = Opening.mono ((List.range n).map X) j
  | 0, j, hj => by
    have : j = 0 := by rw [Nat.pow_zero] at hj; omega
    subst this
    rfl
  | n + 1, j, hj => by
    have hlen : ((List.range n).map X).length = n := by simp
    rw [List.range_succ, List.map_append, List.map_singleton, progTab_succ]
    by_cases h : j < 2 ^ n
    · rw [(mono_snoc (X n) ((List.range n).map X) j (by rw [hlen]; exact h)).1, ← progTab_false X n j h, ite_eq_left h]
      rfl
    · have h2 : j - 2 ^ n < 2 ^ n := by have := pow_succ2 n; omega
      have s2 := (mono_snoc (X n) ((List.range n).map X) (j - 2 ^ n) (by rw [hlen]; exact h2)).2
      rw [hlen, Nat.add_sub_cancel' (Nat.le_of_not_lt h)] at s2
      rw [s2, ← progTab_false X n _ h2, ite_eq_right h]
      try rfl

/-! ## Frames of the tables -/

theorem adr_sum (x y z : Nat) (h : x + y = z) : adr x + adr y = adr z := by rw [← adr_plus, h]

theorem keeps_put64 {M b : Bytes} {out : UInt64 → Prop} (K : Keeps M b out) {S : UInt64} (v : UInt64)
    (h1 : 0x200000000 ≤ S.toNat) (h2 : S.toNat + 8 ≤ 0x300000000) : Keeps M (put64 b S v) out :=
  fun z hz ho => by rw [put64_apart _ (fun h => hz (stack_byte h1 h2 h))]; exact K z hz ho

/-- A byte outside the table is none of an entry's. -/
theorem within_entry {t N j : Nat} {z : UInt64} (hz : ¬ Within t N z) (hj : 24 * j + 24 ≤ N) (hN : t + N ≤ 2 ^ 64) :
    ¬ (z - adr (t + 24 * j) < 24) := by
  intro h
  apply hz
  unfold Within
  have e : z - adr t = (z - adr (t + 24 * j)) + adr (24 * j) := by rw [adr_plus]; grind
  have h' := UInt64.lt_iff_toNat_lt.mp h
  simp only [UInt64.reduceToNat] at h'
  rw [e, UInt64.toNat_add, toNat_adr (a := 24 * j) (by omega)]
  omega

theorem keeps_call {M b b' : Bytes} {t N j : Nat} (K : Keeps M b (Within t N)) (hk : ∀ z, ¬ (z - adr (t + 24 * j) < 24) → b' z = b z)
    (hj : 24 * j + 24 ≤ N) (hN : t + N ≤ 2 ^ 64) : Keeps M b' (Within t N) :=
  fun z hz ho => by rw [hk z (within_entry ho hj hN)]; exact K z hz ho

/-- An element outside the table and the stack, where both are all that changed. -/
theorem keeps_elt {M b : Bytes} {t N A : Nat} (K : Keeps M b (Within t N)) (hA : Ok24 A) (hs : A + 24 ≤ t ∨ t + N ≤ A)
    (hN : t + N ≤ 2 ^ 64) (ht : t < 2 ^ 64) : eltAt b (adr A) = eltAt M (adr A) ∧ (Canon M (adr A) → Canon b (adr A)) := by
  have bytes : ∀ i, i < 6 → ∀ j, j < 4 → M (adr A + cOf i + j) = b (adr A + cOf i + j) := by
    intro i hi j hj
    unfold Ok24 at hA
    have hA' : (adr A).toNat = A := toNat_adr (by omega)
    have e := word_byte (adr A) (by rw [hA']; omega) i hi j hj
    rw [hA'] at e
    have hj' := UInt64.lt_iff_toNat_lt.mp hj
    simp only [UInt64.reduceToNat] at hj'
    refine (K _ ?_ ?_).symm
    · unfold InStack; rw [e]; omega
    · unfold Within
      rw [sub_toNat, e, toNat_adr ht]
      split <;> omega
  exact ⟨(eltAt_congr bytes).symm, canon_congr bytes⟩

theorem elt_byte_in (A : UInt64) (i : Nat) (j : UInt64) (hj : j < 4) : A + cOf i + j - A < 24 := by
  have e : A + cOf i + j - A = cOf i + j := by grind
  rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  have h1 := cOf_le i
  have h2 := UInt64.lt_iff_toNat_lt.mp hj
  simp only [UInt64.reduceToNat] at h1 h2 ⊢
  omega

/-- An element apart from two places, where only those two changed. -/
theorem elt_kept2 {b b' : Bytes} {A D1 D2 : UInt64} (hk : ∀ z, ¬ (z - D1 < 24) → ¬ (z - D2 < 24) → b' z = b z)
    (h1 : Sep A D1) (h2 : Sep A D2) : eltAt b' A = eltAt b A ∧ (Canon b A → Canon b' A) := by
  have bytes : ∀ i, i < 6 → ∀ j, j < 4 → b (A + cOf i + j) = b' (A + cOf i + j) := fun i hi j hj =>
    (hk _ (h1.apart _ (elt_byte_in A i j hj)) (h2.apart _ (elt_byte_in A i j hj))).symm
  exact ⟨(eltAt_congr bytes).symm, canon_congr bytes⟩

theorem stack_apart24 {y A : UInt64} (hy : y.toNat < 0x300000000) (hA : 0x300000000 ≤ A.toNat) (hA2 : A.toNat + 24 ≤ 2 ^ 64) :
    ¬ (y - A < 24) := by
  rw [UInt64.lt_iff_toNat_lt, sub_toNat]; simp only [UInt64.reduceToNat]; split <;> omega

/-- A word of the stack, where only an element in the heap changed. -/
theorem stack_word {b b' : Bytes} {S A : UInt64} (hk : ∀ z, ¬ (z - A < 24) → b' z = b z) (hS : S.toNat + 8 ≤ 0x300000000)
    (hA : 0x300000000 ≤ A.toNat) (hA2 : A.toNat + 24 ≤ 2 ^ 64) : get64 b' S = get64 b S :=
  get64_congr fun i hi => by
    refine hk _ (stack_apart24 ?_ hA hA2)
    have := UInt64.lt_iff_toNat_lt.mp hi
    simp only [UInt64.reduceToNat] at this
    rw [UInt64.toNat_add]; omega

/-! ## What `tableF` does -/

def tabHead : List Insn := [mov r6 r1, mov r7 r2, mov r9 r3, movi r0 1, st64 r6 0 r0, movi r0 0, st64 r6 8 r0, st64 r6 16 r0, movi r8 24]

def subPart (eq : Bool) : Code := if eq then .seq (.ops [mov r1 r6, mov r2 r6, mov r3 r6, add r3 r8]) (.call fSub) else .ops []

def innerBody (eq : Bool) : Code :=
  .seq (.ops [mov r1 r6, add r1 r8, mov r2 r6, mov r3 r7]) (.seq (.call fMul) (.seq (subPart eq) (.ops [addi r6 24, ld64 r0 fp (-16)])))

def outerBody (eq : Bool) : Code := .seq (.ops [st64 fp (-8) r8, mov r0 r6, add r0 r8, st64 fp (-16) r0])
  (.seq (.loop (innerBody eq) ⟨.lt, r6, .reg r0⟩) (.ops [sub r6 r8, add r8 r8, addi r7 24, addi r9 (-1)]))

theorem tableF_eq (eq : Bool) : tableF eq fMul fSub = .seq (.ops tabHead) (.loop (outerBody eq) ⟨.ne, r9, .imm 0⟩) := rfl

theorem holds_lt (a b : Reg) (u : St) : Cond.holds ⟨.lt, a, .reg b⟩ u = decide (u.reg a < u.reg b) := by
  simp only [Cond.holds, Src.val, evalJcc64]
  rfl

/-- Round `i` of the table at `t`, `e` entries into it: those below `e` and their doubles made, the others as the round found them. -/
def TabAt (eq : Bool) (X : Nat → Ext) (t i e : Nat) (b : Bytes) : Prop :=
  ∀ j, j < 2 ^ i → Canon b (adr (t + 24 * j)) ∧
    eltAt b (adr (t + 24 * j)) = (if j < e then lowOf eq (X i) (progTab eq X i j) else progTab eq X i j) ∧
    (j < e → Canon b (adr (t + 24 * (2 ^ i + j))) ∧
      eltAt b (adr (t + 24 * (2 ^ i + j))) = CommRingOps.mul (progTab eq X i j) (X i))

/-- **`tableF`**: from the `count` canonical coordinates at `x`, the `2^count` entries at `t` are `progTab`'s, canonical, and no byte
changed outside them and the stack. -/
theorem table_spec {fs : List Code} (F : HasField fs) (eq : Bool) {f : Nat} (hf : fs[f]? = some (tableF eq fMul fSub))
    (t x count : Nat) {D n : Nat} {s t0 : St}
    (h : Exec fs D (.seq (.ops [const r1 (.ofNat t), const r2 (.ofNat x), movi r3 (Int32.ofNat count)]) (.call f)) s n t0)
    (ctx : Ctx 64 s) (c1 : 1 ≤ count) (c32 : count < 32) (ht : 0x300000000 ≤ t) (htn : t + 24 * 2 ^ count ≤ 2 ^ 64)
    (hxt : t + 24 * 2 ^ count ≤ x ∨ x + 24 * count ≤ t)
    (hxs : ∀ j, j < count → Ok24 (x + 24 * j) ∧ canonAt s.mem.byte (x + 24 * j)) :
    (∀ j, j < 2 ^ count → canonAt t0.mem.byte (t + 24 * j) ∧
      elt t0.mem.byte (t + 24 * j) = progTab eq (fun i => elt s.mem.byte (x + 24 * i)) count j) ∧
    Keeps s.mem.byte t0.mem.byte (Within t (24 * 2 ^ count)) := by
  obtain ⟨-, cf1, cf2⟩ := ctx
  have cf1' : 0x200000000 ≤ (s.reg 10).toNat := cf1
  have cf2' : (s.reg 10).toNat + 4096 * 64 ≤ 0x300000000 := cf2
  clear cf1 cf2
  obtain ⟨s1, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, e1⟩ := exec_ops h1 (fun _ e => by cases e)
  have m1 : s1.mem = s.mem := by rw [e1]; asm []
  have q1 : s1.enter.reg 1 = adr t := by rw [enter_reg _ _ (by decide), e1]; asm []
  have q2 : s1.enter.reg 2 = adr x := by rw [enter_reg _ _ (by decide), e1]; asm []
  have q3 : s1.enter.reg 3 = adr count := by rw [enter_reg _ _ (by decide), e1]; asm [sext_ofNat (n := count) (by omega)]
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
  obtain ⟨t', rfl⟩ := hr.straight (by cases eq <;> rfl)
  have hx : Exec fs d' (tableF eq fMul fSub) s1.enter m t' := hr
  rw [tableF_eq] at hx
  obtain ⟨u0, _, _, hu0, hl, -⟩ := exec_seq hx
  obtain ⟨-, eu0⟩ := exec_ops hu0 (fun _ e => by cases e)
  clear hx hu0 hr h2 h
  rw [leave_mem]
  generalize hX : (fun i => elt s.mem.byte (x + 24 * i)) = X
  have hXi : ∀ i, X i = eltAt s.mem.byte (adr (x + 24 * i)) := fun i => by rw [← hX]; rfl
  generalize hN : 2 ^ count = N at htn hxt ⊢
  have N1 : 1 ≤ N := by rw [← hN]; exact Nat.one_le_two_pow
  have tl : t < 2 ^ 64 := by omega
  -- the frame's words
  obtain ⟨S8, hS8⟩ : ∃ S, S = s1.enter.reg 10 + 18446744073709551608 := ⟨_, rfl⟩
  obtain ⟨S16, hS16⟩ : ∃ S, S = s1.enter.reg 10 + 18446744073709551600 := ⟨_, rfl⟩
  have hS8n : S8.toNat = (s.reg 10).toNat + 4088 := by rw [hS8, sub8 (by omega), qf]; omega
  have hS16n : S16.toNat = (s.reg 10).toNat + 4080 := by rw [hS16, sub16 (by omega), qf]; omega
  -- the entries, and the coordinates
  have okT : ∀ j, j < N → Ok24 (t + 24 * j) := fun j hj => ⟨by omega, by omega⟩
  have aT : ∀ j, j < N → (adr (t + 24 * j)).toNat = t + 24 * j := fun j hj => toNat_adr (by omega)
  have sTT : ∀ j j', j < N → j' < N → j ≠ j' → Sep (adr (t + 24 * j)) (adr (t + 24 * j')) := fun j j' hj hj' hne =>
    sep_of (okT j hj) (okT j' hj') (by unfold SepN; omega)
  have sXT : ∀ i j, i < count → j < N → Sep (adr (x + 24 * i)) (adr (t + 24 * j)) := fun i j hi hj =>
    sep_of (hxs i hi).1 (okT j hj) (by have := (hxs i hi).1; unfold Ok24 at this; unfold SepN; omega)
  have kX : ∀ b : Bytes, Keeps s.mem.byte b (Within t (24 * N)) → ∀ i, i < count →
      eltAt b (adr (x + 24 * i)) = X i ∧ Canon b (adr (x + 24 * i)) := fun b K i hi => by
    have := keeps_elt K (hxs i hi).1 (by omega) (by omega) tl
    exact ⟨by rw [this.1, hXi], this.2 (hxs i hi).2⟩
  -- one round's entries
  have inner : ∀ i, i < count → ∀ (w y : St) (k : Nat), Exec fs d' (.loop (innerBody eq) ⟨.lt, r6, .reg r0⟩) w k y →
      w.reg 6 = adr (t + 24 * 0) → w.reg 7 = adr (x + 24 * i) → w.reg 8 = adr (24 * 2 ^ i) → w.reg 10 = s1.enter.reg 10 →
      get64 w.mem.byte S16 = adr (t + 24 * 2 ^ i) → TabAt eq X t i 0 w.mem.byte → Keeps s.mem.byte w.mem.byte (Within t (24 * N)) →
      y.reg 6 = adr (t + 24 * 2 ^ i) ∧ y.reg 7 = adr (x + 24 * i) ∧ y.reg 8 = adr (24 * 2 ^ i) ∧ y.reg 9 = w.reg 9 ∧
      y.reg 10 = s1.enter.reg 10 ∧ TabAt eq X t i (2 ^ i) y.mem.byte ∧ Keeps s.mem.byte y.mem.byte (Within t (24 * N)) := by
    intro i hi w y k hl w6 w7 w8 w10 wS wT wK
    have hP : 2 ^ (i + 1) ≤ N := by rw [← hN]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have p2 := pow_succ2 i
    have P1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    let I : St → Prop := fun v => ∃ e, e < 2 ^ i ∧ v.reg 6 = adr (t + 24 * e) ∧ v.reg 7 = adr (x + 24 * i) ∧
      v.reg 8 = adr (24 * 2 ^ i) ∧ v.reg 9 = w.reg 9 ∧ v.reg 10 = s1.enter.reg 10 ∧ get64 v.mem.byte S16 = adr (t + 24 * 2 ^ i) ∧
      TabAt eq X t i e v.mem.byte ∧ Keeps s.mem.byte v.mem.byte (Within t (24 * N))
    let Q : St → Prop := fun y => y.reg 6 = adr (t + 24 * 2 ^ i) ∧ y.reg 7 = adr (x + 24 * i) ∧ y.reg 8 = adr (24 * 2 ^ i) ∧
      y.reg 9 = w.reg 9 ∧ y.reg 10 = s1.enter.reg 10 ∧ TabAt eq X t i (2 ^ i) y.mem.byte ∧
      Keeps s.mem.byte y.mem.byte (Within t (24 * N))
    have step : ∀ v k' v', I v → Exec fs d' (innerBody eq) v k' v' →
        (Cond.holds ⟨.lt, r6, .reg r0⟩ v' = false → Q v') ∧ (Cond.holds ⟨.lt, r6, .reg r0⟩ v' = true → I v') := by
      intro v k' v' ⟨e, he, v6, v7, v8, v9, v10, vS, vT, vK⟩ hb
      obtain ⟨w1, _, _, hw1, hb2, -⟩ := exec_seq hb
      obtain ⟨-, ew1⟩ := exec_ops hw1 (fun _ e => by cases e)
      obtain ⟨w2, _, _, hm, hb3, -⟩ := exec_seq hb2
      obtain ⟨w3, _, _, hsub, hw4, -⟩ := exec_seq hb3
      obtain ⟨-, ev'⟩ := exec_ops hw4 (fun _ e => by cases e)
      have eL : e < N := by omega
      have eH : 2 ^ i + e < N := by omega
      have a1 : w1.reg 1 = adr (t + 24 * (2 ^ i + e)) := by
        rw [ew1]; asm [v6, v8]; exact adr_sum _ _ _ (by omega)
      have a2 : w1.reg 2 = adr (t + 24 * e) := by rw [ew1]; asm [v6]
      have a3 : w1.reg 3 = adr (x + 24 * i) := by rw [ew1]; asm [v7]
      have am : w1.mem = v.mem := by rw [ew1]; asm []
      have a6 : w1.reg 6 = v.reg 6 := by rw [ew1]; asm []
      have a7 : w1.reg 7 = v.reg 7 := by rw [ew1]; asm []
      have a8 : w1.reg 8 = v.reg 8 := by rw [ew1]; asm []
      have a9 : w1.reg 9 = v.reg 9 := by rw [ew1]; asm []
      have a10 : w1.reg 10 = v.reg 10 := by rw [ew1]; asm []
      clear ew1 hw1
      obtain ⟨cL, eLv, -⟩ := vT e he
      rw [ite_eq_right (Nat.lt_irrefl e)] at eLv
      obtain ⟨eX, cX⟩ := kX _ vK i hi
      have := call_op F .mul hm (by rw [am, a2]; exact cL) (by rw [am, a3]; exact cX) (fun h => by cases h)
        (.inr (by rw [a2, a1]; exact sTT _ _ eL eH (by omega))) (.inr (by rw [a3, a1]; exact sXT _ _ hi eH))
      rw [a1, a2, a3, am] at this
      obtain ⟨cH, vH, kH, -, -, rH⟩ := this
      have vH' : eltAt w2.mem.byte (adr (t + 24 * (2 ^ i + e))) = CommRingOps.mul (progTab eq X i e) (X i) := by
        rw [vH, eLv, eX]; rfl
      have kL := elt_kept kH (sTT _ _ eL eH (by omega))
      have sw : (∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → w3.reg q = w2.reg q) ∧
          (∀ z, ¬ (z - adr (t + 24 * e) < 24) → w3.mem.byte z = w2.mem.byte z) ∧
          Canon w3.mem.byte (adr (t + 24 * e)) ∧ eltAt w3.mem.byte (adr (t + 24 * e)) = lowOf eq (X i) (progTab eq X i e) ∧
          Canon w3.mem.byte (adr (t + 24 * (2 ^ i + e))) ∧
          eltAt w3.mem.byte (adr (t + 24 * (2 ^ i + e))) = CommRingOps.mul (progTab eq X i e) (X i) := by
        cases eq with
        | false =>
          obtain ⟨-, rfl⟩ := exec_ops hsub (fun _ e => by cases e)
          exact ⟨fun _ _ => rfl, fun _ _ => rfl, kL.2 cL, kL.1.trans eLv, cH, vH'⟩
        | true =>
          obtain ⟨w2', _, _, hw2', hc2, -⟩ := exec_seq hsub
          obtain ⟨-, ew2'⟩ := exec_ops hw2' (fun _ e => by cases e)
          have b1 : w2'.reg 1 = adr (t + 24 * e) := by rw [ew2']; asm [rH 6 (by decide), a6, v6]
          have b2 : w2'.reg 2 = adr (t + 24 * e) := by rw [ew2']; asm [rH 6 (by decide), a6, v6]
          have b3 : w2'.reg 3 = adr (t + 24 * (2 ^ i + e)) := by
            rw [ew2']; asm [rH 6 (by decide), a6, v6, rH 8 (by decide), a8, v8]; exact adr_sum _ _ _ (by omega)
          have bm : w2'.mem = w2.mem := by rw [ew2']; asm []
          have breg : ∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → w2'.reg q = w2.reg q := fun q hq => by
            rw [ew2']
            refine run_reg q _ w2 ?_
            have h1 : q ≠ 1 := fun e => by rw [e] at hq; exact absurd hq.1 (by decide)
            have h2 : q ≠ 2 := fun e => by rw [e] at hq; exact absurd hq.1 (by decide)
            have h3 : q ≠ 3 := fun e => by rw [e] at hq; exact absurd hq.1 (by decide)
            simp [mov, add, Insn.dst, r1, r2, r3, r6, r8, Ne.symm h1, Ne.symm h2, Ne.symm h3]
          clear ew2' hw2'
          have := call_op F .sub hc2 (by rw [bm, b2]; exact kL.2 cL) (by rw [bm, b3]; exact cH) (fun h => by cases h)
            (.inl (b2.trans b1.symm)) (.inr (by rw [b3, b1]; exact sTT _ _ eH eL (by omega)))
          rw [b1, b2, b3, bm] at this
          obtain ⟨c3, v3, k3, -, -, r3'⟩ := this
          have kH3 := elt_kept k3 (sTT _ _ eH eL (by omega))
          refine ⟨fun q hq => (r3' q hq).trans (breg q hq), k3, c3, ?_, kH3.2 cH, kH3.1.trans vH'⟩
          rw [v3, kL.1, eLv, vH']
          rfl
      obtain ⟨sreg, sk, cL3, eL3, cH3, eH3⟩ := sw
      have kv3 : ∀ z, ¬ (z - adr (t + 24 * (2 ^ i + e)) < 24) → ¬ (z - adr (t + 24 * e) < 24) → w3.mem.byte z = v.mem.byte z :=
        fun z h1 h2 => by rw [sk z h2, kH z h1]
      have reg3 : ∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → w3.reg q = w1.reg q := fun q hq => (sreg q hq).trans (rH q hq)
      have x6 : v'.reg 6 = adr (t + 24 * (e + 1)) := by
        rw [ev']; asm []; rw [reg3 6 (by decide), a6, v6, adr_step]
      have x0 : v'.reg 0 = adr (t + 24 * 2 ^ i) := by
        have : v'.reg 0 = get64 w3.mem.byte S16 := by rw [ev', hS16]; asm []; rw [reg3 10 (by decide), a10, v10]
        rw [this, stack_word sk (by omega) (by rw [aT e eL]; omega) (by rw [aT e eL]; omega),
          stack_word kH (by omega) (by rw [aT _ eH]; omega) (by rw [aT _ eH]; omega), vS]
      have x7 : v'.reg 7 = adr (x + 24 * i) := by rw [ev']; asm []; rw [reg3 7 (by decide), a7, v7]
      have x8 : v'.reg 8 = adr (24 * 2 ^ i) := by rw [ev']; asm []; rw [reg3 8 (by decide), a8, v8]
      have x9 : v'.reg 9 = w.reg 9 := by rw [ev']; asm []; rw [reg3 9 (by decide), a9, v9]
      have x10 : v'.reg 10 = s1.enter.reg 10 := by rw [ev']; asm []; rw [reg3 10 (by decide), a10, v10]
      have xm : v'.mem = w3.mem := by rw [ev']; asm []
      clear ev' hw4
      have xK : Keeps s.mem.byte v'.mem.byte (Within t (24 * N)) := by
        rw [xm]; exact keeps_call (keeps_call vK kH (by omega) (by omega)) sk (by omega) (by omega)
      have xS : get64 v'.mem.byte S16 = adr (t + 24 * 2 ^ i) := by
        rw [xm, stack_word sk (by omega) (by rw [aT e eL]; omega) (by rw [aT e eL]; omega),
          stack_word kH (by omega) (by rw [aT _ eH]; omega) (by rw [aT _ eH]; omega), vS]
      have xT : TabAt eq X t i (e + 1) v'.mem.byte := by
        rw [xm]
        intro j hj
        obtain ⟨cj, ej, hj2⟩ := vT j hj
        by_cases hje : j = e
        · subst hje
          exact ⟨cL3, by rw [eL3, ite_eq_left (Nat.lt_succ_self j)], fun _ => ⟨cH3, eH3⟩⟩
        · have kj := elt_kept2 kv3 (sTT j _ (by omega) eH (by omega)) (sTT j e (by omega) eL hje)
          refine ⟨kj.2 cj, ?_, fun hlt => ?_⟩
          · rw [kj.1, ej]
            by_cases hje' : j < e
            · rw [ite_eq_left hje', ite_eq_left (show j < e + 1 by omega)]
            · rw [ite_eq_right hje', ite_eq_right (show ¬ j < e + 1 by omega)]
          · obtain ⟨cj2, ej2⟩ := hj2 (by omega)
            have kj2 := elt_kept2 kv3 (sTT (2 ^ i + j) _ (by omega) eH (by omega)) (sTT (2 ^ i + j) e (by omega) eL (by omega))
            exact ⟨kj2.2 cj2, by rw [kj2.1, ej2]⟩
      have lt : (Cond.holds ⟨.lt, r6, .reg r0⟩ v' = true) ↔ e + 1 < 2 ^ i := by
        rw [holds_lt, x6, x0, decide_eq_true_iff, UInt64.lt_iff_toNat_lt, toNat_adr (by omega), toNat_adr (by omega)]
        omega
      refine ⟨fun hc => ?_, fun hc => ⟨e + 1, lt.mp hc, x6, x7, x8, x9, x10, xS, xT, xK⟩⟩
      have he1 : e + 1 = 2 ^ i := by
        have : ¬ (e + 1 < 2 ^ i) := fun h => by rw [← lt] at h; rw [h] at hc; cases hc
        omega
      rw [he1] at x6 xT
      exact ⟨x6, x7, x8, x9, x10, xT, xK⟩
    exact loop_inv I Q step _ _ _ hl ⟨0, P1, w6, w7, w8, rfl, w10, wS, wT, wK⟩
  -- the rounds
  let I : St → Prop := fun u => ∃ i, i < count ∧ u.reg 6 = adr t ∧ u.reg 7 = adr (x + 24 * i) ∧ u.reg 8 = adr (24 * 2 ^ i) ∧
    (u.reg 9).toNat = count - i ∧ u.reg 10 = s1.enter.reg 10 ∧
    (∀ j, j < 2 ^ i → Canon u.mem.byte (adr (t + 24 * j)) ∧ eltAt u.mem.byte (adr (t + 24 * j)) = progTab eq X i j) ∧
    Keeps s.mem.byte u.mem.byte (Within t (24 * N))
  let Q : St → Prop := fun u =>
    (∀ j, j < N → Canon u.mem.byte (adr (t + 24 * j)) ∧ eltAt u.mem.byte (adr (t + 24 * j)) = progTab eq X count j) ∧
    Keeps s.mem.byte u.mem.byte (Within t (24 * N))
  have ostep : ∀ u k u', I u → Exec fs d' (outerBody eq) u k u' →
      (Cond.holds ⟨.ne, r9, .imm 0⟩ u' = false → Q u') ∧ (Cond.holds ⟨.ne, r9, .imm 0⟩ u' = true → I u') := by
    intro u k u' ⟨i, hi, u6, u7, u8, u9, u10, uT, uK⟩ hb
    obtain ⟨w0, _, _, hw0, hb2, -⟩ := exec_seq hb
    obtain ⟨-, ew0⟩ := exec_ops hw0 (fun _ e => by cases e)
    obtain ⟨y, _, _, hin, hy, -⟩ := exec_seq hb2
    obtain ⟨-, eu'⟩ := exec_ops hy (fun _ e => by cases e)
    have hP : 2 ^ (i + 1) ≤ N := by rw [← hN]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have p2 := pow_succ2 i
    have b0 : w0.mem.byte = put64 (put64 u.mem.byte S8 (adr (24 * 2 ^ i))) S16 (adr t + adr (24 * 2 ^ i)) := by
      rw [ew0, hS8, hS16]; asm [u6, u8, u10]
    rw [adr_sum _ _ _ rfl] at b0
    have w06 : w0.reg 6 = adr (t + 24 * 0) := by rw [ew0]; asm [u6, Nat.add_zero]
    have w07 : w0.reg 7 = adr (x + 24 * i) := by rw [ew0]; asm [u7]
    have w08 : w0.reg 8 = adr (24 * 2 ^ i) := by rw [ew0]; asm [u8]
    have w09 : w0.reg 9 = u.reg 9 := by rw [ew0]; asm []
    have w010 : w0.reg 10 = s1.enter.reg 10 := by rw [ew0]; asm [u10]
    clear ew0 hw0
    have w0S : get64 w0.mem.byte S16 = adr (t + 24 * 2 ^ i) := by rw [b0]; exact get64_put64 _ _ _
    have w0T : TabAt eq X t i 0 w0.mem.byte := by
      intro j hj
      obtain ⟨c, e⟩ := uT j hj
      have k1 := heap_elt u.mem.byte (adr (24 * 2 ^ i)) (okT j (by omega)) (show S8.toNat + 8 ≤ 0x300000000 by omega)
      have k2 := heap_elt (put64 u.mem.byte S8 (adr (24 * 2 ^ i))) (adr (t + 24 * 2 ^ i)) (okT j (by omega))
        (show S16.toNat + 8 ≤ 0x300000000 by omega)
      rw [b0]
      exact ⟨k2.2 (k1.2 c), by rw [k2.1, k1.1, e, ite_eq_right (Nat.not_lt_zero j)], fun h => absurd h (Nat.not_lt_zero j)⟩
    have w0K : Keeps s.mem.byte w0.mem.byte (Within t (24 * N)) := by
      rw [b0]; exact keeps_put64 (keeps_put64 uK _ (by omega) (by omega)) _ (by omega) (by omega)
    obtain ⟨y6, y7, y8, y9, y10, yT, yK⟩ := inner i hi w0 y _ hin w06 w07 w08 w010 w0S w0T w0K
    have z6 : u'.reg 6 = adr t := by
      rw [eu']; asm [sub_next]; rw [y6, y8, adr_plus, UInt64.add_sub_cancel]
    have z7 : u'.reg 7 = adr (x + 24 * (i + 1)) := by rw [eu']; asm [sub_next]; rw [y7, adr_step]
    have z8 : u'.reg 8 = adr (24 * 2 ^ (i + 1)) := by rw [eu']; asm [sub_next]; rw [y8]; exact adr_sum _ _ _ (by omega)
    have z9 : (u'.reg 9).toNat = count - i - 1 := by
      have : u'.reg 9 = y.reg 9 + 0xffffffffffffffff := by rw [eu']; asm [sub_next]
      rw [this, toNat_dec (by rw [y9, w09, u9]; omega), y9, w09, u9]
    have z10 : u'.reg 10 = s1.enter.reg 10 := by rw [eu']; asm [sub_next]; exact y10
    have zm : u'.mem = y.mem := by rw [eu']; asm [sub_next]
    clear eu' hy
    have zT : ∀ j, j < 2 ^ (i + 1) → Canon u'.mem.byte (adr (t + 24 * j)) ∧
        eltAt u'.mem.byte (adr (t + 24 * j)) = progTab eq X (i + 1) j := by
      intro j hj
      rw [zm, progTab_succ]
      by_cases hjP : j < 2 ^ i
      · obtain ⟨c, e, -⟩ := yT j hjP
        rw [ite_eq_left hjP] at e
        exact ⟨c, by rw [e, ite_eq_left hjP]⟩
      · obtain ⟨-, -, hh⟩ := yT (j - 2 ^ i) (by omega)
        obtain ⟨c, e⟩ := hh (by omega)
        rw [show 2 ^ i + (j - 2 ^ i) = j by omega] at c e
        exact ⟨c, by rw [e, ite_eq_right hjP]⟩
    have zK : Keeps s.mem.byte u'.mem.byte (Within t (24 * N)) := by rw [zm]; exact yK
    rw [holds_ne0r]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have z : u'.reg 9 = 0 := by simpa using hc
      have hc1 : i + 1 = count := by have := z9; rw [z] at this; simp at this; omega
      have eN : 2 ^ (i + 1) = N := by rw [hc1, hN]
      rw [hc1] at zT
      exact ⟨fun j hj => zT j (by rw [hc1] at eN; omega), zK⟩
    · have z : u'.reg 9 ≠ 0 := by simpa using hc
      have : count - i - 1 ≠ 0 := fun e => z (UInt64.toNat_inj.mp (by rw [z9, e]; rfl))
      exact ⟨i + 1, by omega, z6, z7, z8, by rw [z9]; omega, z10, zT, zK⟩
  -- the start
  have um : u0.mem.byte = put64 (put64 (put64 s.mem.byte (adr t) 1) (adr t + 8) 0) (adr t + 16) 0 := by
    rw [eu0]; asm [tabHead, q1, qm]
  have I0 : I u0 := by
    obtain ⟨fr, c0, e0⟩ := put3_elt s.mem.byte (adr t) 1 (.inr rfl)
    refine ⟨0, by omega, by rw [eu0]; asm [tabHead, q1], by rw [eu0]; asm [tabHead, q2, Nat.add_zero],
      by rw [eu0]; asm [tabHead, Nat.reducePow]; rfl, by rw [eu0]; asm [tabHead, q3]; rw [toNat_adr (by omega), Nat.sub_zero],
      by rw [eu0]; asm [tabHead], fun j hj => ?_, fun z hz hw => ?_⟩
    · have : j = 0 := by rw [Nat.pow_zero] at hj; omega
      subst this
      rw [um]
      rw [Nat.mul_zero, Nat.add_zero]
      exact ⟨c0, e0.trans ofWords_v1⟩
    · rw [um]
      refine fr z fun h => hw ?_
      unfold Within
      have := UInt64.lt_iff_toNat_lt.mp h
      simp only [UInt64.reduceToNat] at this
      omega
  exact loop_inv I Q ostep _ _ _ hl I0

/-- **`eqTable`**: the table of `eq(x, ·)` of the `count` elements at `x`, canonical, at `t`, and no byte changed outside it and the
stack. -/
theorem stepOk_eqTable (E : Env) {fs : List Code} (F : HasField fs) (hf : fs[fEqTable]? = some (tableF true fMul fSub))
    (t x count : Nat) : StepOk E fs (.eqTable t x count) := by
  intro _ D s n t0 h ctx pre
  obtain ⟨c1, c32, ht, htn, hxt, hxs⟩ := pre
  obtain ⟨he, hk⟩ := table_spec F true hf t x count h ctx c1 c32 ht htn hxt hxs
  exact ⟨fun j hj => ⟨(he j hj).1, (he j hj).2.trans (progTab_true _ count j hj)⟩, hk⟩

/-- **`monomials`**: the `2^count` monomials of the `count` elements at `x`, canonical, at `t`, and no byte changed outside them and
the stack. -/
theorem stepOk_monomials (E : Env) {fs : List Code} (F : HasField fs) (hf : fs[fMonomials]? = some (tableF false fMul fSub))
    (t x count : Nat) : StepOk E fs (.monomials t x count) := by
  intro _ D s n t0 h ctx pre
  obtain ⟨c1, c32, ht, htn, hxt, hxs⟩ := pre
  obtain ⟨he, hk⟩ := table_spec F false hf t x count h ctx c1 c32 ht htn hxt hxs
  exact ⟨fun j hj => ⟨(he j hj).1, (he j hj).2.trans (progTab_false _ count j hj)⟩, hk⟩

#assert_std_axioms SolanaLift.LastProof.stepOk_dot SolanaLift.LastProof.stepOk_word SolanaLift.LastProof.stepOk_eqTable
  SolanaLift.LastProof.stepOk_monomials

end SolanaLift.LastProof
